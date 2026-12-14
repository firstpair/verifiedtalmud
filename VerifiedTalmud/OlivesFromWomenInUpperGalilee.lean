import VerifiedTalmud.Catalog
/-! 119a:19–20. The first flag marks a small gift, the second that it comes from a woman. From women they take only small amounts. The flags mark his view and the Upper Galilee. There one may buy olives in small amounts from women. He is taken as the Tanna of Usha, rabban-shimon-b-gamliel-(ii). -/
namespace Talmud.OlivesFromWomenInUpperGalilee
open Catalog

def paragraph19 : List String := ["גבאי", "צדקה", "לוקחין", "מהן", "דבר", "מועט", "אבל", "לא", "דבר", "מרובה"]
def paragraph20 : List String := ["והבדדין", "לוקחין", "מהן", "זיתים", "במידה", "ושמן", "במידה", "אבל", "לא", "זיתים", "במועט", "ושמן", "במועט", "רשב\"ג", "אומר", "לוקחין", "מנשים", "זיתים", "במועד", "בגליל", "העליון", "שפעמים", "אדם", "בוש", "למכור", "על", "פתח", "ביתו", "ונותן", "לאשתו", "ומוכרת"]

def words : List String := paragraph19 ++ paragraph20
abbrev collectorsTake (small fromWomen : Bool) : Bool := small || !fromWomen
abbrev olivesFromWomen (rsgView upperGalilee : Bool) : Bool := rsgView && upperGalilee

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 23).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 10 = ["גבאי", "צדקה", "לוקחין", "מהן", "דבר", "מועט", "אבל", "לא", "דבר", "מרובה"]) ∧
    (collectorsTake true w = true ∧ collectorsTake false true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 25).take 6 = ["לוקחין", "מנשים", "זיתים", "במועד", "בגליל", "העליון"]) ∧
    (olivesFromWomen true true = true ∧ olivesFromWomen r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.OlivesFromWomenInUpperGalilee
