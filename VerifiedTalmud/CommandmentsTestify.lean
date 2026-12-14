import VerifiedTalmud.Catalog
/-! 4b:15–16. Count testifying for Israel and striking the nations in the face. One clause is read of Israel and the other of the nations. -/
namespace Talmud.CommandmentsTestify
open Catalog

def paragraph15 : List String := ["אמר", "רבי", "יהושע", "בן", "לוי", "כל", "מצות", "שישראל", "עושין", "בעולם", "הזה", "באות", "ומעידות", "אותם", "לעולם", "הבא", "שנאמר", "(ישעיהו", "מג,", "ט)", "יתנו", "עידיהם", "ויצדקו", "ישמעו", "ויאמרו", "אמת", "יתנו", "עידיהם", "ויצדקו", "אלו", "ישראל", "ישמעו", "ויאמרו", "אמת", "אלו", "עובדי", "כוכבים"]
def paragraph16 : List String := ["ואמר", "רבי", "יהושע", "בן", "לוי", "כל", "מצות", "שישראל", "עושין", "בעולם", "הזה", "באות", "וטורפות", "אותם", "לעובדי", "כוכבים", "לעולם", "הבא", "על", "פניהם", "שנאמר", "(דברים", "ד,", "ו)", "ושמרתם", "ועשיתם", "כי", "היא", "חכמתכם", "ובינתכם", "לעיני", "העמים", "נגד", "העמים", "לא", "נאמר", "אלא", "לעיני", "העמים", "מלמד", "שבאות", "וטורפות", "לעובדי", "כוכבים", "על", "פניהם", "לעוה\"ב"]

def words : List String := paragraph15 ++ paragraph16


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 2).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (t s : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 11).take 5 = ["באות", "ומעידות", "אותם", "לעולם", "הבא"] ∧
     (words.drop 78).take 5 = ["וטורפות", "לעובדי", "כוכבים", "על", "פניהם"]) ∧
    (t = 1 → s = 1 → t + s = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (i n : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 26).take 11 = ["יתנו", "עידיהם", "ויצדקו", "אלו", "ישראל", "ישמעו", "ויאמרו", "אמת", "אלו", "עובדי", "כוכבים"]) ∧
    (i = 1 → n = 1 → i + n = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CommandmentsTestify
