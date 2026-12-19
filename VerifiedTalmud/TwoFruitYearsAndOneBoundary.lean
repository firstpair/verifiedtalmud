import VerifiedTalmud.Catalog
/-! 10a:3. For the planting described in the baraita, restrict attention to fruit classified by the day in Shevat. The report through Rabbi Ḥiyya bar Abba, Rabbi Yoḥanan and Rabbi Yannai places the change on the fifteenth. Compare corresponding Shevat dates one year apart. The same cutoff keeps fourth-year status into the fifth calendar year, then advances both counts. -/
namespace Talmud.TwoFruitYearsAndOneBoundary
open Catalog

def words : List String := ["פעמים", "שברביעית", "ועדיין", "אסורה", "משום", "ערלה", "ופעמי'", "שבחמישית", "ועדיין", "אסורה", "משום", "רבעי"]

def context10ap2 : List String := ["מה\"מ", "א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "ומטו", "בה", "משמיה", "דר'", "ינאי", "אמר", "קרא", "(ויקרא", "יט,", "כד)", "ובשנה", "הרביעית", "ובשנה", "החמישית"]
def context10ap1 : List String := ["ופירות", "נטיעה", "זו", "אסורין", "עד", "ט\"ו", "בשבט", "אם", "לערלה", "ערלה", "ואם", "לרבעי", "רבעי"]
def fruitYear (calendar day : Nat) := if day < 15 then calendar - 1 else calendar
def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((context10ap2.drop 2).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context10ap2.drop 5).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rabbi-yannai» then decide ((context10ap2.drop 10).take 2 = ["דר'", "ינאי"]) else
  false

theorem textualCase (day : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 0).take 6 = ["פעמים", "שברביעית", "ועדיין", "אסורה", "משום", "ערלה"]) ∧
    (((context10ap1.drop 3).take 10 = ["אסורין", "עד", "ט\"ו", "בשבט", "אם", "לערלה", "ערלה", "ואם", "לרבעי", "רבעי"]) ∧ (1 ≤ day → (fruitYear 4 day = 3 ↔ day ≤ 14))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold fruitYear
  split <;> omega

theorem consequence (day : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 6).take 6 = ["ופעמי'", "שבחמישית", "ועדיין", "אסורה", "משום", "רבעי"]) ∧
    (((context10ap1.drop 3).take 10 = ["אסורין", "עד", "ט\"ו", "בשבט", "אם", "לערלה", "ערלה", "ואם", "לרבעי", "רבעי"]) ∧ ((fruitYear 5 day = 4 ↔ fruitYear 4 day = 3) ∧ (fruitYear 5 day = 5 ↔ 15 ≤ day))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold fruitYear
  split <;> omega

end Talmud.TwoFruitYearsAndOneBoundary
