import VerifiedTalmud.Catalog
/-! 10b:18. Preserve the order of the verse and distinguish writing from speech. The last two terms move from kingship to the named figure Vashti. -/
namespace Talmud.YonatansFourReadingsOfTheBabylonVerse
open Catalog

def words : List String := ["ר'", "יונתן", "פתח", "לה", "פיתחא", "להאי", "פרשתא", "מהכא", "(ישעיהו", "יד,", "כב)", "וקמתי", "עליהם", "וגו'", "והכרתי", "לבבל", "שם", "ושאר", "ונין", "ונכד", "נאם", "ה'", "שם", "זה", "הכתב", "שאר", "זה", "לשון", "נין", "זה", "מלכות", "ונכד", "זו", "ושתי"]

inductive Reading where | script | language | kingship | vashti deriving DecidableEq
abbrev sequence := [Reading.script, .language, .kingship, .vashti]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan» then decide ((words.drop 1).take 1 = ["יונתן"]) else
  if p = «vashti» then decide ((words.drop 33).take 1 = ["ושתי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «vashti» = true ∧
     (words.drop 22).take 6 = ["שם", "זה", "הכתב", "שאר", "זה", "לשון"]) ∧
    (sequence.take 2 = [.script,.language]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «vashti» = true ∧
     (words.drop 28).take 6 = ["נין", "זה", "מלכות", "ונכד", "זו", "ושתי"]) ∧
    (sequence.drop 2 = [.kingship,.vashti] ∧ sequence.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YonatansFourReadingsOfTheBabylonVerse
