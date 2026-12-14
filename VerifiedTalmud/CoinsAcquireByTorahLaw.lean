import VerifiedTalmud.Catalog
/-! 46b:6–9. Rav Naḥman follows Rabbi Yoḥanan: coins acquire by Torah law and pulling is a rabbinic decree. Flags: payment, pulling, Rabbi Yoḥanan’s view. Reish Lakish holds that pulling is explicit in the Torah, so payment alone does not acquire. -/
namespace Talmud.CoinsAcquireByTorahLaw
open Catalog

def paragraph6 : List String := ["מאי", "טעמיה", "דרב", "נחמן", "סבר", "לה", "כרבי", "יוחנן", "דאמר", "דבר", "תורה", "מעות", "קונות", "ומפני", "מה", "אמרו", "משיכה", "קונה", "גזירה", "שמא", "יאמר", "לו", "נשרפו", "חטיך", "בעלייה"]
def paragraph7 : List String := ["ומלתא", "דשכיחא", "גזרו", "ביה", "רבנן", "מלתא", "דלא", "שכיחא", "לא", "גזרו", "ביה", "רבנן"]
def paragraph8 : List String := ["ולריש", "לקיש", "דאמר", "משיכה", "מפורשת", "מן", "התורה", "הניחא", "אי", "סבר", "לה", "כרב", "ששת", "מתרץ", "לה", "כרב", "ששת"]
def paragraph9 : List String := ["אלא", "אי", "סבר", "לה", "כרב", "נחמן", "דאמר", "פירי", "לא", "עבדי", "חליפין", "ומטבע", "לא", "קני", "היכי", "מתרץ", "לה", "על", "כרחך", "כרב", "ששת", "מתרץ", "לה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev acquiresByTorah (coinPaid pulled yohananView : Bool) := pulled || (yohananView && coinPaid)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 2 = ["דרב", "נחמן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["כרבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 37).take 2 = ["ולריש", "לקיש"]) else
  if p = «rav-sheshet» then decide ((words.drop 48).take 2 = ["כרב", "ששת"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 9).take 4 = ["דבר", "תורה", "מעות", "קונות"]) ∧
    (acquiresByTorah true p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (c y : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 40).take 4 = ["משיכה", "מפורשת", "מן", "התורה"]) ∧
    (acquiresByTorah true false false = false ∧ acquiresByTorah c true y = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases y <;> decide

end Talmud.CoinsAcquireByTorahLaw
