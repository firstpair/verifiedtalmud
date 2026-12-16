import VerifiedTalmud.Catalog
/-! 38a:2. Both occurrences identify Nicanor. The origin is Alexandria in Egypt. The singular quantity is explicit. The final clause still denies that the sea had subsided. -/
namespace Talmud.NicanorsDoorsDuringTheStorm
open Catalog

def words : List String := ["ניקנור", "נעשו", "נסים", "לדלתותיו", "ת\"ר", "מה", "נסים", "נעשו", "לדלתותיו", "אמרו", "כשהלך", "ניקנור", "להביא", "דלתות", "מאלכסנדריא", "של", "מצרים", "בחזירתו", "עמד", "עליו", "נחשול", "שבים", "לטבעו", "נטלו", "אחת", "מהן", "והטילוה", "לים", "ועדיין", "לא", "נח", "הים", "מזעפו"]

abbrev voyage116 := (words[14]!,words[16]!)
abbrev aftermath116 := words.drop 28

def inPassage (p : Person) : Bool :=
  if p = «nikanor» then decide ((words.drop 0).take 1 = ["ניקנור"]) else
  false

theorem textualCase  :
    (inPassage «nikanor» = true ∧
     (words.drop 0).take 4 = ["ניקנור", "נעשו", "נסים", "לדלתותיו"] ∧
     (words.drop 10).take 7 = ["כשהלך", "ניקנור", "להביא", "דלתות", "מאלכסנדריא", "של", "מצרים"]) ∧
    (words[0]? = words[11]? ∧ voyage116 = ("מאלכסנדריא","מצרים")) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «nikanor» = true ∧
     (words.drop 23).take 10 = ["נטלו", "אחת", "מהן", "והטילוה", "לים", "ועדיין", "לא", "נח", "הים", "מזעפו"]) ∧
    (words[24]? = some "אחת" ∧ aftermath116 = ["ועדיין","לא","נח","הים","מזעפו"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NicanorsDoorsDuringTheStorm
