import VerifiedTalmud.Catalog
/-! 4:14:1. The order of definitions and the placement of the ruling in the Mishnah. -/
namespace Talmud.ThreeKinshipTests
open Catalog

def words : List String := ["משנה:", "וְאֵי", "זֶהוּ", "מַמְזֵר", "כָּל", "שְׁאֵר", "בָּשָׂר", "שֶׁהוּא", "בְלֹא", "יָבוֹא", "דִּבְרֵי", "רִבִּי", "עֲקִיבָא.", "שִׁמְעוֹן", "הַתִּימְנִי", "אוֹמֵר", "כָּל", "שֶׁחַיָיבִים", "עָלָיו", "כָּרֵת", "בִּידֵי", "שָׁמַיִם", "וַהֲלָכָה", "כִדְבָרָיו.", "רִבִּי", "יְהוֹשֻׁעַ", "אוֹמֵר", "כָּל", "שֶׁחַיָיבִים", "עָלָיו", "מִיתַת", "בֵּית", "דִּין."]

def positions := [(«rabbi-akiva»,8),(«shimon-hatimni»,19),(«rabbi-yehoshua-b-hananyah»,30)]
def endorsed (p : Person) := ∃ i, (p,i) ∈ positions ∧ (words.drop (i+3)).take 2 = ["וַהֲלָכָה","כִדְבָרָיו."]
theorem sequence : positions.map Prod.fst = [«rabbi-akiva»,«shimon-hatimni»,«rabbi-yehoshua-b-hananyah»] ∧
    words[19]? = some "כָּרֵת" ∧ words.drop 30 = ["מִיתַת","בֵּית","דִּין."] := by decide
theorem selection (p : Person) : endorsed p ↔ p = «shimon-hatimni» := by
  have a : (words.drop (8+3)).take 2 ≠ ["וַהֲלָכָה","כִדְבָרָיו."] := by decide
  have b : (words.drop (19+3)).take 2 = ["וַהֲלָכָה","כִדְבָרָיו."] := by decide
  have c : (words.drop (30+3)).take 2 ≠ ["וַהֲלָכָה","כִדְבָרָיו."] := by decide
  constructor
  · rintro ⟨i,h,e⟩
    simp [positions] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (a e).elim
    · rfl
    · exact (c e).elim
  · rintro rfl
    exact ⟨19,by simp [positions],b⟩

end Talmud.ThreeKinshipTests
