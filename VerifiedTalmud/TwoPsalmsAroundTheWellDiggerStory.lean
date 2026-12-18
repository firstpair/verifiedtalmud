import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 50a:22. The preceding narrative and aligned translation identify the son as Neḥunya the well-digger’s son. Keep the family relationship distinct from the speaker of the next interpretation. The verse is Psalm 89:8. This occurrence of Rabbi Neḥunya has no patronymic. Use a passage-specific attribution without deciding whether he is identical with another Neḥunya. -/
namespace Talmud.TwoPsalmsAroundTheWellDiggerStory
open Catalog

def words : List String := ["אמר", "רבי", "אחא", "אף", "על", "פי", "כן", "מת", "בנו", "בצמא", "שנאמר", "(תהלים", "נ,", "ג)", "וסביביו", "נשערה", "מאד", "מלמד", "שהקדוש", "ברוך", "הוא", "מדקדק", "עם", "סביביו", "אפילו", "כחוט", "השערה", "ר'", "נחוניא", "אמר", "מהכא", "(תהלים", "פט,", "ח)", "אל", "נערץ", "בסוד", "קדושים", "רבה", "ונורא", "על", "כל", "סביביו"]

abbrev support1270 (first : Bool) := if first then («rav-aha»,50,3) else («nehunya-psalm-reader-bava-kamma»,89,8)
abbrev account1270 := («rav-aha»,«son-of-nehunya-well-digger»)

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 1).take 2 = ["רבי", "אחא"]) else
  if p = «son-of-nehunya-well-digger» then decide ((words.drop 8).take 1 = ["בנו"]) else
  if p = «nehunya-psalm-reader-bava-kamma» then decide ((words.drop 28).take 1 = ["נחוניא"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha» = true ∧
     inPassage «son-of-nehunya-well-digger» = true ∧
     inPassage «nehunya-psalm-reader-bava-kamma» = true ∧
     (words.drop 0).take 17 = ["אמר", "רבי", "אחא", "אף", "על", "פי", "כן", "מת", "בנו", "בצמא", "שנאמר", "(תהלים", "נ,", "ג)", "וסביביו", "נשערה", "מאד"]) ∧
    (account1270.2 = «son-of-nehunya-well-digger» ∧ account1270.1 = (support1270 true).1 ∧ (support1270 true).2 = (50,3)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-aha» = true ∧
     inPassage «son-of-nehunya-well-digger» = true ∧
     inPassage «nehunya-psalm-reader-bava-kamma» = true ∧
     (words.drop 27).take 7 = ["ר'", "נחוניא", "אמר", "מהכא", "(תהלים", "פט,", "ח)"]) ∧
    (support1270 false = («nehunya-psalm-reader-bava-kamma»,89,8) ∧ (support1270 true).2 ≠ (support1270 false).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoPsalmsAroundTheWellDiggerStory
