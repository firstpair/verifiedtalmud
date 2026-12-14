import VerifiedTalmud.Catalog
/-! 13b:3–4. The flags say which of the two wives dies. If either dies, the conditions leave the other married to him; the passage goes on to ask what happens if one dies in the middle of the service. The number counts the widows of one brother; the flag records the amplification “his yevama, his yevama”. Reading “house” as one wife would bar levirate marriage with either of two widows. The objection is by Rav Asi, or Rav Avira; Rav Asi is not linked because the catalog has two entries for the name. -/
namespace Talmud.TwoYevamotFromOneHouse
open Catalog

def paragraph3 : List String := ["אלא", "לחדא", "אמר", "לה", "הרי", "זה", "גיטיך", "על", "מנת", "שלא", "תמות", "חברתיך", "ולחדא", "אמר", "לה", "ה\"ז", "גיטיך", "על", "מנת", "שאכנס", "אני", "לבית", "הכנסת", "דאי", "מייתא", "הא", "קיימא", "הא", "ואי", "מייתא", "הא", "קיימא", "הא", "מאי", "איכא", "למימר", "דילמא", "מייתא", "חברתה", "בפלגא", "דעבודה", "ועבד", "ליה", "עבודה", "למפרע", "בשני", "בתים", "אי", "חזי", "לה", "דקא", "בעיא", "למימת", "קדים", "איהו", "ועייל", "לבית", "הכנסת", "ומשוי", "לגיטא", "דהא", "גיטא", "למפרע"]
def paragraph4 : List String := ["מתקיף", "לה", "רב", "אסי", "ואיתימא", "רב", "עוירא", "אלא", "מעתה", "שתי", "יבמות", "הבאות", "מבית", "אחד", "לא", "יתייבמו", "(דברים", "כה,", "ז)", "יבמתו", "יבמתו", "ריבה"]

def words : List String := paragraph3 ++ paragraph4
abbrev keepsAWife (firstDies secondDies : Bool) : Bool := !firstDies || !secondDies
abbrev leviratePermitted (widows : Nat) (amplified : Bool) : Bool := decide (widows ≤ 1) || amplified

def inPassage (p : Person) : Bool :=
  if p = «rav-avira» then decide ((words.drop 67).take 3 = ["ואיתימא", "רב", "עוירא"]) else
  false

theorem textualCase  :
    (inPassage «rav-avira» = true ∧
     (words.drop 23).take 10 = ["דאי", "מייתא", "הא", "קיימא", "הא", "ואי", "מייתא", "הא", "קיימא", "הא"]) ∧
    (keepsAWife true false = true ∧ keepsAWife false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-avira» = true ∧
     (words.drop 72).take 7 = ["שתי", "יבמות", "הבאות", "מבית", "אחד", "לא", "יתייבמו"]) ∧
    (leviratePermitted 2 false = false ∧ leviratePermitted 2 true = true ∧ leviratePermitted 1 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoYevamotFromOneHouse
