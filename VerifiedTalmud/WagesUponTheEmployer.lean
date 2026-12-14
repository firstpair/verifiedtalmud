import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 111a:2–4. The first flag marks that he told them the employer pays, the second that he hired them for the employer. Yehuda bar Mareimar instructed his attendant so; Mareimar and Mar Zutra hired for each other. The first flag marks workers who expect payment today, the second a delay. They know they rely on market day, as Rabba bar Rav Huna says; the separate prohibition of putting off payment still applies. -/
namespace Talmud.WagesUponTheEmployer
open Catalog

def paragraph2 : List String := ["לא", "צריכא", "דאמר", "להו", "שכרכם", "על", "בעל", "הבית"]
def paragraph3 : List String := ["יהודה", "בר", "מרימר", "א\"ל", "לשמעיה", "זיל", "אגיר", "לי", "פועלים", "ואימא", "להו", "שכרכם", "על", "בעל", "הבית", "מרימר", "ומר", "זוטרא", "אגרי", "להדדי"]
def paragraph4 : List String := ["אמר", "רבה", "בר", "רב", "הונא", "הני", "שוקאי", "דסורא", "לא", "עברי", "משום", "בל", "תלין", "מידע", "ידעי", "דעל", "יומא", "דשוקא", "סמיכי", "אבל", "משום", "בל", "תשהא", "ודאי", "עובר:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev middlemanExempt (saidOwnerPays hiredForOwner : Bool) := saidOwnerPays && hiredForOwner
abbrev violatesDelay (expectPayToday delayed : Bool) := expectPayToday && delayed

def inPassage (p : Person) : Bool :=
  if p = «yehudah-b-mareimar» then decide ((words.drop 8).take 3 = ["יהודה", "בר", "מרימר"]) else
  if p = «mareimar» then decide ((words.drop 23).take 3 = ["מרימר", "ומר", "זוטרא"]) else
  if p = «mar-zutra» then decide ((words.drop 24).take 3 = ["ומר", "זוטרא", "אגרי"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 29).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (s h : Bool) :
    (inPassage «yehudah-b-mareimar» = true ∧
     inPassage «mareimar» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 13).take 10 = ["זיל", "אגיר", "לי", "פועלים", "ואימא", "להו", "שכרכם", "על", "בעל", "הבית"]) ∧
    (middlemanExempt s h = true ↔ (s = true ∧ h = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

theorem consequence (d : Bool) :
    (inPassage «yehudah-b-mareimar» = true ∧
     inPassage «mareimar» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 36).take 5 = ["לא", "עברי", "משום", "בל", "תלין"]) ∧
    (violatesDelay false d = false ∧ violatesDelay true true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WagesUponTheEmployer
