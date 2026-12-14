import VerifiedTalmud.Catalog
/-! 57b:10–11. Rabba bar Sheila: to match the early, late and summer births. Each season contributes one gathering. The flags mark the times before Pesaḥ, Shavuot and Sukkot, the dates of the mishna. Rabbi Tanḥum son of Rav Ḥiyya of Kefar Akko gives the reason. -/
namespace Talmud.ThreeGatheringsOfTheTithe
open Catalog

def paragraph10 : List String := ["גמ׳", "מאי", "שנא", "תלת", "אמר", "רבה", "בר", "שילא", "לקבל", "חורפי", "ואפלי", "וקייטי"]
def paragraph11 : List String := ["ומאי", "שנא", "בהני", "זימני", "אמר", "רבי", "תנחום", "בריה", "דרב", "חייא", "איש", "כפר", "עכו"]

def words : List String := paragraph10 ++ paragraph11
abbrev gatherings (early late summer : Nat) : Nat := early + late + summer
abbrev beforeFestival (pesach shavuot sukkot : Bool) := pesach || shavuot || sukkot

def inPassage (p : Person) : Bool :=
  if p = «rabba-bar-sheila» then decide ((words.drop 5).take 3 = ["רבה", "בר", "שילא"]) else
  if p = «rabbi-tanhum-son-of-rav-hiyya-of-kefar-akko» then decide ((words.drop 17).take 8 = ["רבי", "תנחום", "בריה", "דרב", "חייא", "איש", "כפר", "עכו"]) else
  false

theorem textualCase (a : Nat) :
    (inPassage «rabba-bar-sheila» = true ∧
     inPassage «rabbi-tanhum-son-of-rav-hiyya-of-kefar-akko» = true ∧
     (words.drop 1).take 11 = ["מאי", "שנא", "תלת", "אמר", "רבה", "בר", "שילא", "לקבל", "חורפי", "ואפלי", "וקייטי"]) ∧
    (gatherings 1 1 1 = 3 ∧ gatherings a 0 0 = a) := by
  refine ⟨by decide, ?_⟩
  unfold gatherings
  omega

theorem consequence (s k : Bool) :
    (inPassage «rabba-bar-sheila» = true ∧
     inPassage «rabbi-tanhum-son-of-rav-hiyya-of-kefar-akko» = true ∧
     (words.drop 12).take 4 = ["ומאי", "שנא", "בהני", "זימני"]) ∧
    (beforeFestival true s k = true ∧ beforeFestival false false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases k <;> decide

end Talmud.ThreeGatheringsOfTheTithe
