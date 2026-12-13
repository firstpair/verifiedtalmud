import VerifiedTalmud.Catalog
/-! 16b:16–17. Read the first and last names from the line about the song. The two role assignments in the counterfactual give exactly the reverse sequence. Model the reported role reversal as a swap of two distinct identities. Repeating it restores both identities, although a single switch changes both positions. -/
namespace Talmud.DavidAndSaulInTheReversal
open Catalog

def paragraph16 : List String := ["ודאתן", "עלה", "מיהא", "אחרונים", "מכלל", "דאיכא", "ראשונים", "ראשונים", "מאי", "היא", "(שמואל", "ב", "כב,", "א)", "וידבר", "דוד", "לה'", "את", "דברי", "השירה", "הזאת", "ביום", "הציל", "ה'", "אותו", "מכף", "כל", "אויביו", "ומכף", "שאול"]
def paragraph17 : List String := ["אמר", "לו", "הקב\"ה", "לדוד", "דוד", "שירה", "אתה", "אומר", "על", "מפלתו", "של", "שאול", "אלמלי", "אתה", "שאול", "והוא", "דוד", "איבדתי", "כמה", "דוד", "מפניו"]

def words : List String := paragraph16 ++ paragraph17
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def reversal := ((words.drop 43).take 4).map letters
def sung := ((words.drop 15).take 15).map letters

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 15).take 1 = ["דוד"]) else
  if p = «king-saul» then decide ((words.drop 29).take 1 = ["שאול"]) else
  false

theorem textualCase  :
    (inPassage «king-david» = true ∧
     inPassage «king-saul» = true ∧
     (words.drop 14).take 2 = ["וידבר", "דוד"] ∧
     (words.drop 28).take 2 = ["ומכף", "שאול"] ∧
     (words.drop 42).take 5 = ["אלמלי", "אתה", "שאול", "והוא", "דוד"]) ∧
    ([sung.head?,sung.getLast?].reverse = [reversal[1]?,reversal[3]?] ∧ reversal[1]? ≠ reversal[3]?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Person) (h : a ≠ b) :
    (inPassage «king-david» = true ∧
     inPassage «king-saul» = true ∧
     (words.drop 35).take 7 = ["שירה", "אתה", "אומר", "על", "מפלתו", "של", "שאול"] ∧
     (words.drop 42).take 5 = ["אלמלי", "אתה", "שאול", "והוא", "דוד"] ∧
     (words.drop 47).take 4 = ["איבדתי", "כמה", "דוד", "מפניו"]) ∧
    ((a,b).swap.swap = (a,b) ∧ (a,b).swap ≠ (a,b)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl, fun e => h (congrArg Prod.snd e)⟩

end Talmud.DavidAndSaulInTheReversal
