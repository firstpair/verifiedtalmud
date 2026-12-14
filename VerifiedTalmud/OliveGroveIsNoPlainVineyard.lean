import VerifiedTalmud.Catalog
/-! 35a:13–14. The flags mark the vine and the olive. The olive, whose oil goes into meal offerings, also has an aspect of the altar. An olive grove is called “an olive kerem”, never a kerem without qualification; that name is reserved for vines. -/
namespace Talmud.OliveGroveIsNoPlainVineyard
open Catalog

def paragraph13 : List String := ["מה", "להצד", "השוה", "שבהן", "שכן", "יש", "בו", "צד", "מזבח", "ואתי", "נמי", "זית", "דאית", "ביה", "צד", "מזבח"]
def paragraph14 : List String := ["וזית", "מצד", "מזבח", "אתי", "והא", "בהדיא", "כתיב", "ביה", "כרם", "דכתיב", "(שופטים", "טו,", "ה)", "ויבער", "מגדיש", "ועד", "קמה", "ועד", "כרם", "זית", "אמר", "רב", "פפא", "כרם", "זית", "אקרי", "כרם", "סתמא", "לא", "אקרי"]

def words : List String := paragraph13 ++ paragraph14
abbrev altarSide (vine olive : Bool) : Bool := vine || olive
abbrev plainVineyard (vine olive : Bool) : Bool := vine && !olive

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 37).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 9).take 7 = ["ואתי", "נמי", "זית", "דאית", "ביה", "צד", "מזבח"]) ∧
    (altarSide v true = true ∧ altarSide false false = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 39).take 7 = ["כרם", "זית", "אקרי", "כרם", "סתמא", "לא", "אקרי"]) ∧
    (plainVineyard false true = false ∧ plainVineyard true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OliveGroveIsNoPlainVineyard
