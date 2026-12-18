import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 82b:4. Rabbi Meir and Rabbi Yehuda assign different consequences for a broken barrel carried for pay.
MODEL: Count paid and unpaid custodians in separate identical incidents with valid oaths available. Partition them between the oath route and payment. Rabbi Eliezer’s doubt remains separate.
-/
namespace Talmud.BarrelOathRoutes
open Catalog

def test (v : Person) (p u o s : Nat) := (v=«rabbi-meir» ∧ o=p+u ∧ s=0 ∨ v=«rabbi-yehudah-b-ilai» ∧ o=u ∧ s=p)

def attribution4 : List String := ["גמ׳", "תנו", "רבנן", "המעביר", "חבית", "לחבירו", "ממקום", "למקום", "ושברה", "בין", "שומר", "חנם", "בין", "שומר", "שכר", "ישבע", "דברי", "ר'", "מאיר", "רבי", "יהודה", "אומר", "שומר", "חנם", "ישבע", "נושא", "שכר", "ישלם:", "רבי", "אליעזר", "אומר", "זה", "וזה", "ישבע", "ותמיה", "אני", "אם", "יכולין", "זה", "וזה", "לישבע:"]

def participant (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution4.drop 28).take 2 = ["רבי", "אליעזר"]) else
  false

theorem criterion (p u o s : Nat) (h : test «rabbi-meir» p u o s ∨ test «rabbi-yehudah-b-ilai» p u o s) :
    (participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (o+s=p+u ∧ s≤p) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (p u o s x y : Nat) (h : test «rabbi-meir» p u o s) (k : test «rabbi-yehudah-b-ilai» p u x y) :
    (participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (o-x=y-s ∧ (o=x ↔ p=0)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.BarrelOathRoutes
