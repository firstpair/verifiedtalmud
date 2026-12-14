import VerifiedTalmud.Catalog
/-! 51a:18–19. Two general terms before the details are not read as a generalization and a detail but as amplification and restriction. As they say in the West: place the detail between the two generalizations and expound them as generalization, detail and generalization. -/
namespace Talmud.TwoGeneralsWithADetail
open Catalog

def paragraph18 : List String := ["דתנא", "דבי", "רבי", "ישמעאל", "(ויקרא", "י״א,", "ט׳)", "במים", "במים", "שתי", "פעמים", "אין", "זה", "כלל", "ופרט", "אלא", "ריבה", "ומיעט"]
def paragraph19 : List String := ["ורבנן", "אמרי", "כדאמרינן", "במערבא", "כ\"מ", "שאתה", "מוצא", "שתי", "כללות", "הסמוכים", "זה", "לזה", "הטל", "פרט", "ביניהם", "ודונם", "בכלל", "ופרט:"]

def words : List String := paragraph18 ++ paragraph19
def klalUFrat (generals : Nat) (detailBetween : Bool) : Bool := generals == 1 || detailBetween

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 7).take 8 = ["במים", "במים", "שתי", "פעמים", "אין", "זה", "כלל", "ופרט"]) ∧
    (klalUFrat 2 false = false ∧ klalUFrat 1 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 30).take 3 = ["הטל", "פרט", "ביניהם"]) ∧
    (klalUFrat 2 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoGeneralsWithADetail
