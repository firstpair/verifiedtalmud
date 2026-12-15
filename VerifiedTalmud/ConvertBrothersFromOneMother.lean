import VerifiedTalmud.Catalog
/-! 97b:12–13. The first flag marks brothers from the same mother only, the second Rav Aḥa bar Ya‘akov’s view. He disputes even there, since a convert is like a newborn child. They perform neither ḥalitza nor levirate marriage; the Gemara asks whether this is because the wife is forbidden. -/
namespace Talmud.ConvertBrothersFromOneMother
open Catalog

def paragraph12 : List String := ["ואיכא", "דאמר", "פליג", "רב", "אחא", "בר", "יעקב", "אפילו", "באחין", "מן", "האם", "ומ\"ט", "גר", "שנתגייר", "כקטן", "שנולד", "דמי"]
def paragraph13 : List String := ["תנן", "הגיורת", "שנתגיירו", "בניה", "עמה", "לא", "חולצין", "ולא", "מייבמין", "מ\"ט", "לאו", "משום", "דאסירי", "לא", "דאינה", "בתורת", "חליצה", "וייבום", "ושריא", "לעלמא", "ואינהו", "נמי", "שרו"]

def words : List String := paragraph12 ++ paragraph13
abbrev wifeForbidden (maternalOnly followsAha : Bool) : Bool := !maternalOnly || followsAha

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 3).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 2).take 9 = ["פליג", "רב", "אחא", "בר", "יעקב", "אפילו", "באחין", "מן", "האם"]) ∧
    (wifeForbidden true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 18).take 8 = ["הגיורת", "שנתגיירו", "בניה", "עמה", "לא", "חולצין", "ולא", "מייבמין"]) ∧
    (wifeForbidden false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConvertBrothersFromOneMother
