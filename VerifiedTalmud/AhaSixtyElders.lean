import VerifiedTalmud.Catalog
/-! 64b:7. Count the speaker as one of the sixty and as the sole exception. This is a numerical bound. It does not identify the three earlier individuals as members of the sixty. -/
namespace Talmud.AhaSixtyElders
open Catalog

def words : List String := ["רב", "גידל", "איעקר", "מפרקיה", "דרב", "הונא", "רבי", "חלבו", "איעקר", "מפרקיה", "דרב", "הונא", "רב", "ששת", "איעקר", "מפרקיה", "דרב", "הונא", "רב", "אחא", "בר", "יעקב", "אחדתיה", "סוסכינתא", "תליוה", "בארזא", "דבי", "רב", "ונפק", "מיניה", "כהוצא", "ירקא", "אמר", "רב", "אחא", "בר", "יעקב", "שיתין", "סבי", "הוינא", "וכולהו", "איעקור", "מפרקיה", "דרב", "הונא", "לבר", "מאנא", "דקיימי", "בנפשאי", "(קהלת", "ז,", "יב)", "החכמה", "תחיה", "בעליה:"]

def report (affected spared : Nat) := affected + spared = 60 ∧ spared = 1

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 1).take 1 = ["גידל"]) else
  if p = «rav-huna» then decide ((words.drop 5).take 1 = ["הונא"]) else
  if p = «rav-sheshet» then decide ((words.drop 13).take 1 = ["ששת"]) else
  false

theorem textualCase (a s : Nat) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 0).take 2 = ["רב", "גידל"] ∧
     (words.drop 12).take 2 = ["רב", "ששת"] ∧
     (words.drop 37).take 3 = ["שיתין", "סבי", "הוינא"] ∧
     (words.drop 45).take 2 = ["לבר", "מאנא"]) ∧
    (report a s ↔ a = 59 ∧ s = 1) := by
  refine ⟨by decide, ?_⟩
  unfold report
  omega

theorem consequence (a s : Nat) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 3).take 3 = ["מפרקיה", "דרב", "הונא"] ∧
     (words.drop 40).take 2 = ["וכולהו", "איעקור"] ∧
     (words.drop 45).take 2 = ["לבר", "מאנא"]) ∧
    (report a s → 2 * (a - 3) > a + s) := by
  refine ⟨by decide, ?_⟩
  unfold report
  omega

end Talmud.AhaSixtyElders
