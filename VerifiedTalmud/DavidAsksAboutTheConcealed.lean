import VerifiedTalmud.Catalog
/-! 60b:16–17. The verse counts three mighty men. Each is counted once. The second flag marks the view that holds one liable, which the passage assigns to Rabbi Yehuda against the Rabbis. Rava reports this in the name of Rav Naḥman, whose name is abbreviated. -/
namespace Talmud.DavidAsksAboutTheConcealed
open Catalog

def paragraph16 : List String := ["(שמואל", "ב", "כג,", "טו)", "ויתאוה", "דוד", "ויאמר", "מי", "ישקני", "מים", "מבור", "בית", "לחם", "אשר", "בשער", "ויבקעו", "שלשת", "הגבורים", "במחנה", "פלשתים", "וישאבו", "מים", "מבור", "בית", "לחם", "אשר", "בשער", "[וגו']"]
def paragraph17 : List String := ["מאי", "קא", "מיבעיא", "ליה", "אמר", "רבא", "אמר", "ר\"נ", "טמון", "באש", "קמיבעיא", "ליה", "אי", "כר'", "יהודה", "אי", "כרבנן", "ופשטו", "ליה", "מאי", "דפשטו", "ליה"]

def words : List String := paragraph16 ++ paragraph17
abbrev liableForConcealed (burned strictView : Bool) := burned && strictView

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 4).take 2 = ["ויתאוה", "דוד"]) else
  if p = «rava» then decide ((words.drop 32).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «king-david» = true ∧
     inPassage «rava» = true ∧
     (words.drop 15).take 3 = ["ויבקעו", "שלשת", "הגבורים"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (v : Bool) :
    (inPassage «king-david» = true ∧
     inPassage «rava» = true ∧
     (words.drop 36).take 4 = ["טמון", "באש", "קמיבעיא", "ליה"]) ∧
    (liableForConcealed true v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.DavidAsksAboutTheConcealed
