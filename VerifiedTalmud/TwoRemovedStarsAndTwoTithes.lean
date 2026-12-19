import VerifiedTalmud.Catalog
/-! 12a:1, 12a:6–8. Take the narrative’s removal of two stars as given, with no claim about their total number. At least two are required to recover the initial count by adding them back. Count the rabbinic vegetable rule and the Torah tithe case as distinct applications of the same Tishrei boundary. Stating one first need not change their date. -/
namespace Talmud.TwoRemovedStarsAndTwoTithes
open Catalog

def paragraph1 : List String := ["ומתוך", "ששינו", "מעשיהם", "שינה", "הקב\"ה", "עליהם", "מעשה", "בראשית", "והעלה", "מזל", "כימה", "ביום", "ונטל", "שני", "כוכבים", "והביא", "מבול", "לעולם"]
def paragraph6 : List String := ["ולירקות:", "תנא", "לירקות", "ולמעשרות", "ולנדרים", "לירקות", "מאי", "נינהו", "מעשר", "ירק"]
def paragraph7 : List String := ["היינו", "מעשרות", "תנא", "דרבנן", "וקתני", "דאורייתא"]
def paragraph8 : List String := ["וליתני", "דאורייתא", "ברישא", "איידי", "דחביבא", "ליה", "אקדמה", "ותנא", "דידן", "תנא", "דרבנן", "וכל", "שכן", "דאורייתא"]

def words : List String := paragraph1 ++ paragraph6 ++ paragraph7 ++ paragraph8
def context11bp7 : List String := ["ר'", "אליעזר", "אומר", "אותו", "היום", "י\"ז", "במרחשון", "היה", "יום", "שמזל", "כימה", "עולה", "ביום", "ומעיינות", "מתגברים"]
def left (stars : Nat) := stars - 2
def newYear (vegetable grain : Bool) := vegetable || grain
def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context11bp7.drop 0).take 5 = ["ר'", "אליעזר", "אומר", "אותו", "היום"]) else
  false

theorem stars (n : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 12).take 6 = ["ונטל", "שני", "כוכבים", "והביא", "מבול", "לעולם"]) ∧
    (left n + 2 = n ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold left; omega

theorem twoSources  :
    ((words.drop 23).take 5 = ["לירקות", "מאי", "נינהו", "מעשר", "ירק"] ∧
     (words.drop 30).take 4 = ["תנא", "דרבנן", "וקתני", "דאורייתא"] ∧
     (words.drop 37).take 4 = ["איידי", "דחביבא", "ליה", "אקדמה"]) ∧
    (newYear true false = newYear false true ∧ newYear false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoRemovedStarsAndTwoTithes
