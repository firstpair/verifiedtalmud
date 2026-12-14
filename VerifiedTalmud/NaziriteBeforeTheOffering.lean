import VerifiedTalmud.Catalog
/-! 19a:1. The first flag marks that he has brought the offering, the second the view of Rabbi Yishmael son of Rabbi Yoḥanan ben Beroka. The first Tanna: he is consecrated even though he has not brought it. “He shall consecrate and bring”: he is consecrated only once he has brought it. -/
namespace Talmud.NaziriteBeforeTheOffering
open Catalog

def words : List String := ["ת\"ל", "והזיר", "והביא", "אע\"פ", "שלא", "הביא", "הזיר", "רבי", "ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקה", "אומר", "והזיר", "והביא", "אימתי", "הזיר", "בזמן", "שהביא"]

abbrev consecrated (brought byYishmael : Bool) := !byYishmael || brought

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((words.drop 7).take 8 = ["רבי", "ישמעאל", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 4).take 3 = ["שלא", "הביא", "הזיר"]) ∧
    (consecrated b false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 18).take 4 = ["אימתי", "הזיר", "בזמן", "שהביא"]) ∧
    (consecrated b true = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.NaziriteBeforeTheOffering
