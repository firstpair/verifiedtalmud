import VerifiedTalmud.Catalog
/-! 22a:1–3. The flag marks an edible item; quantity is in olive-bulks. The olive-bulk minimum is said only of edible things, so it does not bound the case of dirt. The flag marks speech that generates a prohibition. The blasphemer speaks and sins but generates no prohibition. Rabbi Akiva, whose argument this is, is named only in the English. -/
namespace Talmud.OathNotToEatAndEatingDirt
open Catalog

def paragraph1 : List String := ["תיפשוט", "דבעי", "רבא", "שבועה", "שלא", "אוכל", "ואכל", "עפר", "בכמה", "תפשוט", "עד", "דאיכא", "כזית", "כי", "קאמרינן", "במידי", "דבר", "אכילה", "קאמרינן"]
def paragraph2 : List String := ["והרי", "קונמות", "קונמות", "נמי", "כמפרש", "דמי:"]
def paragraph3 : List String := ["אמר", "להן", "היכן", "מצינו", "במדבר", "ומביא", "קרבן", "שזה", "מדבר", "ומביא", "קרבן:", "ולא", "והרי", "מגדף", "מדבר", "ואוסר", "קאמרינן", "והאי", "מדבר", "וחוטא", "הוא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev oathBroken (edible : Bool) (oliveBulks : Nat) : Bool := !edible || decide (1 ≤ oliveBulks)
abbrev speechOffering (generatesProhibition : Bool) : Bool := generatesProhibition

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 6 = ["כי", "קאמרינן", "במידי", "דבר", "אכילה", "קאמרינן"]) ∧
    (oathBroken true n = decide (1 ≤ n)) := by
  refine ⟨by decide, ?_⟩
  simp [oathBroken]

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 39).take 7 = ["מדבר", "ואוסר", "קאמרינן", "והאי", "מדבר", "וחוטא", "הוא"]) ∧
    (speechOffering false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OathNotToEatAndEatingDirt
