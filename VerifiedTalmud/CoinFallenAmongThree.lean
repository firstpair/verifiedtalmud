import VerifiedTalmud.Catalog
/-! 26b:3–4. Value is in perutot. With three people he returns it when it is worth a peruta for each, since they may be partners who do not despair. Value is in perutot. Even two perutot oblige him, since one partner may have waived his share to the others. -/
namespace Talmud.CoinFallenAmongThree
open Catalog

def paragraph3 : List String := ["אמר", "רבא", "האי", "דאמרת", "בשלשה", "אינו", "חייב", "להחזיר", "לא", "אמרן", "אלא", "דלית", "ביה", "שוה", "פרוטה", "לכל", "חד", "וחד", "אבל", "אית", "ביה", "שוה", "פרוטה", "לכל", "חד", "וחד", "חייב", "להחזיר", "מאי", "טעמא", "אימור", "שותפי", "נינהו", "ולא", "מיאשו"]
def paragraph4 : List String := ["איכא", "דאמרי", "אמר", "רבא", "אע\"ג", "דלית", "ביה", "אלא", "שוה", "שתי", "פרוטות", "חייב", "להחזיר", "מאי", "טעמא", "אימור", "שותפי", "נינהו", "וחד", "מנייהו", "אחולי", "אחליה", "למנתיה", "גבי", "חבריה"]

def words : List String := paragraph3 ++ paragraph4
abbrev mustReturn (people value : Nat) : Prop := people ≤ 2 ∨ people ≤ value
abbrev mustReturnAlt (people value : Nat) : Prop := people ≤ 2 ∨ 2 ≤ value

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "האי"]) else
  false

theorem textualCase (v : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 18).take 10 = ["אבל", "אית", "ביה", "שוה", "פרוטה", "לכל", "חד", "וחד", "חייב", "להחזיר"]) ∧
    (v = 3 → mustReturn 3 v) := by
  refine ⟨by decide, ?_⟩
  unfold mustReturn
  omega

theorem consequence (v : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 40).take 8 = ["דלית", "ביה", "אלא", "שוה", "שתי", "פרוטות", "חייב", "להחזיר"]) ∧
    (v = 2 → mustReturnAlt 3 v) := by
  refine ⟨by decide, ?_⟩
  unfold mustReturnAlt
  omega

end Talmud.CoinFallenAmongThree
