import VerifiedTalmud.Catalog
/-! 20a:12–13. Deeper than described is impure, lighter is pure; the flags mark a deeper and a lighter shade. Since Rabbi Ḥanina said black is red that was spoiled, one might think a lighter black is also impure; the mishna teaches that it is pure. Rabbi Ḥanina is taken as Rabbi Ḥanina bar Ḥama. -/
namespace Talmud.BlackIsSpoiledRed
open Catalog

def paragraph12 : List String := ["אמר", "עולא", "כולן", "עמוק", "מכן", "טמא", "דיהה", "מכן", "טהור", "כשחור"]
def paragraph13 : List String := ["ואלא", "מאי", "שנא", "שחור", "דנקט", "סד\"א", "הואיל", "ואמר", "רבי", "חנינא", "שחור", "אדום", "הוא", "אלא", "שלקה", "הילכך", "אפילו", "דיהה", "מכן", "נמי", "ליטמא", "קמשמע", "לן"]

def words : List String := paragraph12 ++ paragraph13
abbrev impure (deeper lighter : Bool) : Bool := deeper || !lighter

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 2 = ["אמר", "עולא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 18).take 2 = ["רבי", "חנינא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 3).take 6 = ["עמוק", "מכן", "טמא", "דיהה", "מכן", "טהור"]) ∧
    (impure true l = true ∧ impure false true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (d : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 20).take 5 = ["שחור", "אדום", "הוא", "אלא", "שלקה"]) ∧
    (impure false true = false ∧ impure d false = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BlackIsSpoiledRed
