import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 5b:15–16. In Rav Idi bar Avin’s report from Rav Ḥisda distinguish denying a loan from a deposit. For a deposit at home, without physical possession in hand, testimony must also establish knowledge to exclude temporary evasion. Given the specified testimony, holding the deposit defeats the excuse of searching without a separate showing about its location in the house. The deposit-specific ground still does not apply to a loan. -/
namespace Talmud.AFalseDenialAndASearchForTheDeposit
open Catalog

def paragraph15 : List String := ["אי", "הכי", "הכופר", "בפקדון", "אמאי", "פסול", "לעדות", "נימא", "אשתמוטי", "קא", "משתמיט", "סבר", "עד", "דבחשנא", "ומשכחנא", "ליה"]
def paragraph16 : List String := ["כי", "אמרינן", "הכופר", "בפקדון", "פסול", "לעדות", "כגון", "דאתו", "סהדי", "ואסהידו", "ביה", "דההיא", "שעתא", "איתיה", "לפקדון", "בביתיה", "והוה", "ידע", "א\"נ", "דהוה", "נקיט", "ליה", "בידיה"]

def words : List String := paragraph15 ++ paragraph16
def context5bp12 : List String := ["תדע", "דאמר", "רב", "אידי", "בר", "אבין", "אמר", "רב", "חסדא", "הכופר", "במלוה", "כשר", "לעדות", "בפקדון", "פסול", "לעדות"]
def exposed (testified home knew hand : Bool) := testified && ((home && knew) || hand)
def disqualified (deposit proved : Bool) := deposit && proved
def inPassage (p : Person) : Bool :=
  if p = «rav-idi-bar-avin-unspecified» then decide ((context5bp12.drop 2).take 4 = ["רב", "אידי", "בר", "אבין"]) else
  if p = «rav-chisda» then decide ((context5bp12.drop 6).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem textualCase (testified known : Bool) :
    (inPassage «rav-idi-bar-avin-unspecified» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 2).take 5 = ["הכופר", "בפקדון", "אמאי", "פסול", "לעדות"] ∧
     (words.drop 12).take 4 = ["עד", "דבחשנא", "ומשכחנא", "ליה"] ∧
     (words.drop 23).take 4 = ["דאתו", "סהדי", "ואסהידו", "ביה"] ∧
     (words.drop 29).take 5 = ["איתיה", "לפקדון", "בביתיה", "והוה", "ידע"]) ∧
    (((context5bp12.drop 9).take 7 = ["הכופר", "במלוה", "כשר", "לעדות", "בפקדון", "פסול", "לעדות"]) ∧ (disqualified true (exposed testified true known false) = true ↔ testified = true ∧ known = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases testified <;> cases known <;> decide

theorem consequence (home knows : Bool) :
    (inPassage «rav-idi-bar-avin-unspecified» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 34).take 5 = ["א\"נ", "דהוה", "נקיט", "ליה", "בידיה"]) ∧
    (((context5bp12.drop 9).take 7 = ["הכופר", "במלוה", "כשר", "לעדות", "בפקדון", "פסול", "לעדות"]) ∧ (exposed true home knows true = true ∧ disqualified false (exposed true home knows true) = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases home <;> cases knows <;> decide

end Talmud.AFalseDenialAndASearchForTheDeposit
