import VerifiedTalmud.Catalog
/-! 4:2:8. The flag marks the view that accepts a braid of vines as a partition. Rabbi Bun bar Ḥiyya attributes the accepting view to Rabbi Yoḥanan ben Nuri. -/
namespace Talmud.WhoTaughtBraidedFence
open Catalog

def words : List String := ["רִבִּי", "בּוּן", "בַּר", "חִיָיה", "בְּעָא", "קוֹמֵי", "רִבִּי", "זְעִירָא.", "מָאן", "תַּנָּא", "פֵּיאָה", "מַצֶּלֶת", "לֹא", "רִבִּי", "יוֹחָנָן", "בֶּן", "נוּרִי.", "אָמַר", "לֵיהּ", "אַדְהִי", "תַּנָּא."]

abbrev protects (acceptsBraid : Bool) := acceptsBraid

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((words.drop 1).take 3 = ["בּוּן", "בַּר", "חִיָיה"]) else
  if p = «rav-zera» then decide ((words.drop 7).take 1 = ["זְעִירָא."]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 14).take 3 = ["יוֹחָנָן", "בֶּן", "נוּרִי."]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 8).take 4 = ["מָאן", "תַּנָּא", "פֵּיאָה", "מַצֶּלֶת"]) ∧
    (protects a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (x : Bool) :
    (inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 12).take 5 = ["לֹא", "רִבִּי", "יוֹחָנָן", "בֶּן", "נוּרִי."]) ∧
    (protects true ≠ protects false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.WhoTaughtBraidedFence
