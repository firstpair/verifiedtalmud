import VerifiedTalmud.Catalog
/-! 6a:12–13. Rabbi Abbahu reads “Ekron shall be uprooted” as Caesarea, daughter of Edom. The flags record the Greek period and the Hasmonean victory: it was a peg against Israel until the Hasmoneans prevailed. Clause 1 is the blood out of his mouth, read as their house of altars (code 1); clause 2 is the detestable things, read as their house of idols (code 2). -/
namespace Talmud.EkronCaesareaAndTheVerse
open Catalog

def paragraph12 : List String := ["אמר", "רבי", "אבהו", "(צפניה", "ב,", "ד)", "ועקרון", "תעקר", "זו", "קסרי", "בת", "אדום", "שהיא", "יושבת", "בין", "החולות", "והיא", "היתה", "יתד", "תקועה", "לישראל", "בימי", "יוונים", "וכשגברה", "מלכות", "בית", "חשמונאי", "ונצחום", "היו", "קורין", "אותה", "אחידת", "מגדל", "שיר"]
def paragraph13 : List String := ["אמר", "רבי", "יוסי", "בר", "חנינא", "מאי", "דכתיב", "(זכריה", "ט,", "ז)", "והסירותי", "דמיו", "מפיו", "ושקוציו", "מבין", "שיניו", "ונשאר", "גם", "הוא", "לאלהינו", "והסירותי", "דמיו", "מפיו", "זה", "בית", "במיא", "שלהן", "ושקוציו", "מבין", "שיניו", "זה", "בית", "גליא", "שלהן"]

def words : List String := paragraph12 ++ paragraph13
abbrev stakeAgainstIsrael (greekPeriod hasmoneanVictory : Bool) : Bool := greekPeriod && !hasmoneanVictory
abbrev refers (clause : Nat) : Nat := if clause = 1 then 1 else if clause = 2 then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "אבהו"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 34).take 5 = ["אמר", "רבי", "יוסי", "בר", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 16).take 7 = ["והיא", "היתה", "יתד", "תקועה", "לישראל", "בימי", "יוונים"]) ∧
    (stakeAgainstIsrael true false = true ∧ stakeAgainstIsrael true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 57).take 11 = ["זה", "בית", "במיא", "שלהן", "ושקוציו", "מבין", "שיניו", "זה", "בית", "גליא", "שלהן"]) ∧
    (refers 1 = 1 ∧ refers 2 = 2 ∧ refers 3 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EkronCaesareaAndTheVerse
