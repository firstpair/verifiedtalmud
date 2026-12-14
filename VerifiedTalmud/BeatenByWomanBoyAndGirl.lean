import VerifiedTalmud.Catalog
/-! 53b:18–21. He names one woman, one boy and one girl as the only people who ever bested him. The first flag marks food still in the pot and the second food served in a bowl. One leaves a portion in the bowl, not in the pot. -/
namespace Talmud.BeatenByWomanBoyAndGirl
open Catalog

def paragraph18 : List String := ["אמר", "רבי", "יהושע", "בן", "חנניה", "מימי", "לא", "נצחני", "אדם", "חוץ", "מאשה", "תינוק", "ותינוקת", "אשה", "מאי", "היא", "פעם", "אחת", "נתארחתי", "אצל", "אכסניא", "אחת", "עשתה", "לי", "פולין", "ביום", "ראשון", "אכלתים", "ולא", "שיירתי", "מהן", "כלום", "שנייה", "ולא", "שיירתי", "מהן", "כלום", "ביום", "שלישי", "הקדיחתן", "במלח", "כיון", "שטעמתי", "משכתי", "ידי", "מהן"]
def paragraph19 : List String := ["אמרה", "לי", "רבי", "מפני", "מה", "אינך", "סועד", "אמרתי", "לה", "כבר", "סעדתי", "מבעוד", "יום", "אמרה", "לי", "היה", "לך", "למשוך", "ידיך", "מן", "הפת"]
def paragraph20 : List String := ["אמרה", "לי", "רבי", "שמא", "לא", "הנחת", "פאה", "בראשונים", "ולא", "כך", "אמרו", "חכמים", "אין", "משיירין", "פאה", "באילפס", "אבל", "משיירין", "פאה", "בקערה"]
def paragraph21 : List String := ["תינוקת", "מאי", "היא", "פעם", "אחת", "הייתי", "מהלך", "בדרך", "והיתה", "דרך", "עוברת", "בשדה", "והייתי", "מהלך", "בה", "אמרה", "לי", "תינוקת", "אחת", "רבי", "לא", "שדה", "היא", "זו", "אמרתי", "לה", "לא", "דרך", "כבושה", "היא", "אמרה", "לי", "ליסטים", "כמותך", "כבשוה"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21
abbrev victors (women boys girls : Nat) : Nat := women + boys + girls
abbrev leavePeah (inPot inBowl : Bool) := inBowl && !inPot

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 0).take 5 = ["אמר", "רבי", "יהושע", "בן", "חנניה"]) else
  false

theorem textualCase (w b g : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 5).take 8 = ["מימי", "לא", "נצחני", "אדם", "חוץ", "מאשה", "תינוק", "ותינוקת"]) ∧
    (victors 1 1 1 = 3 ∧ victors w b g = w + b + g) := by
  refine ⟨by decide, ?_⟩
  unfold victors
  omega

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 79).take 8 = ["אין", "משיירין", "פאה", "באילפס", "אבל", "משיירין", "פאה", "בקערה"]) ∧
    (leavePeah true b = false ∧ leavePeah false b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BeatenByWomanBoyAndGirl
