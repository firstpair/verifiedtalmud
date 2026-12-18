import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 8:3:6. The flag marks a male descendant, who follows his Ammonite father and is forbidden forever. Daughters follow the Egyptian mother and are permitted from the third generation. -/
namespace Talmud.GenerationsForConvertedSlaves
open Catalog

def words : List String := ["שְּׁמוּאֵל", "בַּר", "אַבָּא", "בָּעֵי.", "עֲבָדִים", "מַהוּ", "שֶׁיַּעֲלֶה", "לָהֶם", "דּוֹרוֹת.", "הֵיךְ", "עֲבִידָה.", "גֵּר", "עֶבֶד", "עַמּוֹנִי", "שֶׁנָּשָׂא", "לְגִיּוֹרֶת", "שִׁפְחָה", "מִצְרִית", "לְאַחַר", "שְׁלֹשָׁה", "דוֹרוֹת", "נִתְגַיְירוּ.", "אִין", "תֵּימַר.", "עֲבָדִים", "עָלוּ", "לָהֶם", "דּוֹרוֹת", "זְכָרִים", "אֲסוּרִין", "אִיסּוּר", "עוֹלָם", "וּנקֵיבוֹת", "מוּתָּרוֹת", "לְאַחַר", "שְׁלֹשָׁה", "דוֹרוֹת."]

abbrev mayMarryIn (male : Bool) (generation : Nat) : Bool := !male && decide (3 ≤ generation)


def participant (p : Person) : Bool :=
  if p = «rav-shmuel-b-abba» then decide ((words.drop 0).take 3 = ["שְּׁמוּאֵל", "בַּר", "אַבָּא"]) else
  false

theorem textualCase (g : Nat) :
    (participant «rav-shmuel-b-abba» = true) ∧
    (((words.drop 28).take 4 = ["זְכָרִים", "אֲסוּרִין", "אִיסּוּר", "עוֹלָם"]) ∧
    (mayMarryIn true g = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [mayMarryIn]

theorem consequence  :
    (participant «rav-shmuel-b-abba» = true) ∧
    (((words.drop 32).take 5 = ["וּנקֵיבוֹת", "מוּתָּרוֹת", "לְאַחַר", "שְׁלֹשָׁה", "דוֹרוֹת."]) ∧
    (mayMarryIn false 3 = true ∧ mayMarryIn false 2 = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GenerationsForConvertedSlaves
