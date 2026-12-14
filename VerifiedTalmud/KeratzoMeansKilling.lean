import VerifiedTalmud.Catalog
/-! 32b:12. Rav Naḥman bar Yitzḥak cites the verse for Ulla’s gloss; it serves as proof only through Rav Yosef’s translation. The numbers are the percent cut of the windpipe and of the gullet; a majority of each is needed. -/
namespace Talmud.KeratzoMeansKilling
open Catalog

def words : List String := ["הביאו", "לו", "את", "התמיד", "קרצו", "וכו'", "מאי", "קרצו", "אמר", "עולא", "לישנא", "דקטלא", "הוא", "אמר", "רב", "נחמן", "בר", "יצחק", "מאי", "קרא", "(ירמיהו", "מו,", "כ)", "עגלה", "יפהפיה", "מצרים", "קרץ", "מצפון", "בא", "בא", "מאי", "משמע", "כדמתרגם", "רב", "יוסף", "מלכא", "יאי", "הוה", "מצרים", "עממין", "קטולין", "מציפונא", "ייתון", "עלה", "קרצו", "בכמה", "אמר", "עולא", "ברוב", "שנים"]

abbrev shown (verseHasWord translationRendersKilling : Bool) : Bool := verseHasWord && translationRendersKilling
abbrev cutSuffices (windpipe gullet : Nat) : Bool := 50 < windpipe && 50 < gullet

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 8).take 3 = ["אמר", "עולא", "לישנא"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 14).take 6 = ["רב", "נחמן", "בר", "יצחק", "מאי", "קרא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 32).take 3 = ["כדמתרגם", "רב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 32).take 12 = ["כדמתרגם", "רב", "יוסף", "מלכא", "יאי", "הוה", "מצרים", "עממין", "קטולין", "מציפונא", "ייתון", "עלה"]) ∧
    (shown true true = true ∧ shown true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 44).take 6 = ["קרצו", "בכמה", "אמר", "עולא", "ברוב", "שנים"]) ∧
    (cutSuffices 51 51 = true ∧ cutSuffices 51 50 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KeratzoMeansKilling
