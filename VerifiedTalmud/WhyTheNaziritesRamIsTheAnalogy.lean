import VerifiedTalmud.Catalog
/-! 46b:9, 46b:10–11. In the exchange with Rava, contrast every accompanying sacrifice with peace offerings alone. Only a companion of a different class could distinguish those tests. Use the ram as a peace offering with its required basket. In this model the correct designation at slaughter affects sanctification precisely for the linked peace offering. -/
namespace Talmud.WhyTheNaziritesRamIsTheAnalogy
open Catalog

def paragraph9 : List String := ["מי", "דמי", "התם", "ליכא", "זבחים", "אחריני", "בהדיה", "הכא", "דאיכא", "זבחים", "אחריני", "בהדיה", "ליקדשו", "הני", "והני"]
def paragraph10 : List String := ["אלא", "כאיל", "נזיר", "מה", "איל", "נזיר", "אע\"ג", "דאיכא", "זבחים", "אחריני", "שלמים", "הוא", "דמקדשי", "מידי", "אחרינא", "לא", "הכא", "נמי", "לא", "שנא"]
def paragraph11 : List String := ["והתם", "מנלן", "דתניא", "(במדבר", "ו,", "יז)", "ואת", "האיל", "יעשה", "זבח", "שלמים", "לה'", "על", "סל", "המצות", "מלמד", "שהסל", "בא", "חובה", "לאיל", "ושחיטת", "איל", "מקדשן", "לפיכך", "שחטו", "שלא", "לשמו", "לא", "קדשו", "הלחם"]
def context46bp6 : List String := ["אמר", "ליה", "אביי", "לרבא", "מאי", "שנא", "שני", "כבשים", "דמקדשי", "לחם", "ומעכבי", "ומאי", "שנא", "שבעה", "כבשים", "ופר", "ואילים", "דלא", "מקדשי", "לחם", "ולא", "מעכבי"]
def context46bp8 : List String := ["אלא", "כתודה", "מה", "תודה", "שלמים", "אף", "הכא", "נמי", "שלמים"]
def words : List String := paragraph9 ++ paragraph10 ++ paragraph11

def candidate (peace companion requirePeace : Bool) :=
  companion && (!requirePeace || peace)
def consecrates (peace companion proper : Bool) :=
  candidate peace companion true && proper

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context46bp6.drop 2).take 1 = ["אביי"]) else
  if p = «rava» then decide ((context46bp6.drop 3).take 1 = ["לרבא"]) else
  false

theorem alternative (p c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (context46bp6.drop 4).take 7 = ["מאי", "שנא", "שני", "כבשים", "דמקדשי", "לחם", "ומעכבי"] ∧
     (context46bp8.drop 2).take 7 = ["מה", "תודה", "שלמים", "אף", "הכא", "נמי", "שלמים"] ∧
     (words.drop 2).take 5 = ["התם", "ליכא", "זבחים", "אחריני", "בהדיה"] ∧
     (words.drop 7).take 8 = ["הכא", "דאיכא", "זבחים", "אחריני", "בהדיה", "ליקדשו", "הני", "והני"]) ∧
    (candidate p c true ≠ candidate p c false ↔ p = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

theorem ram (p c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 21).take 7 = ["אע\"ג", "דאיכא", "זבחים", "אחריני", "שלמים", "הוא", "דמקדשי"] ∧
     (words.drop 55).take 10 = ["ושחיטת", "איל", "מקדשן", "לפיכך", "שחטו", "שלא", "לשמו", "לא", "קדשו", "הלחם"]) ∧
    (consecrates p c true ≠ consecrates p c false ↔ p = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.WhyTheNaziritesRamIsTheAnalogy
