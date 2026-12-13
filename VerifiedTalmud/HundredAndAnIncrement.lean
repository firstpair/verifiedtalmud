import VerifiedTalmud.Catalog
/-! 6:9:8. Rabbi Ḥizkiya contrasts the usual strict bound with an inclusive one here. The difference is confined to equality. In whole units any positive addition to one hundred satisfies both tests. -/
namespace Talmud.HundredAndAnIncrement
open Catalog

def words : List String := ["תַּנֵּי", "רִבִּי", "חִזְקִיָּה.", "כָּל", "מַה", "שֶׁאָסַרְתִּי", "לָךְ", "בְּמָקוֹם", "אַחֵר", "הִתַּרְתִּי", "לָךְ", "כָּאן.", "לְפִי", "שֶׁבְּכָל", "מָקוֹם", "מֵאָה", "אָסּוּר.", "מֵאָה", "וְעוֹד", "מוּתָּר.", "וָכָא", "אֲפִילוּ", "מֵאָה", "מוּתָּר."]

def allowed (here : Bool) (n : Nat) := 100 < n ∨ (here = true ∧ n = 100)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hizkiyah» then decide ((words.drop 1).take 2 = ["רִבִּי", "חִזְקִיָּה."]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-hizkiyah» = true ∧
     (words.drop 13).take 11 = ["שֶׁבְּכָל", "מָקוֹם", "מֵאָה", "אָסּוּר.", "מֵאָה", "וְעוֹד", "מוּתָּר.", "וָכָא", "אֲפִילוּ", "מֵאָה", "מוּתָּר."]) ∧
    ((allowed true n ∧ ¬ allowed false n) ↔ n = 100) := by
  refine ⟨by decide, ?_⟩
  simp [allowed] <;> omega

theorem consequence (x : Nat) :
    (inPassage «rabbi-hizkiyah» = true ∧
     (words.drop 17).take 3 = ["מֵאָה", "וְעוֹד", "מוּתָּר."]) ∧
    (0 < x → allowed true (100+x) ∧ allowed false (100+x)) := by
  refine ⟨by decide, ?_⟩
  simp [allowed] <;> omega

end Talmud.HundredAndAnIncrement
