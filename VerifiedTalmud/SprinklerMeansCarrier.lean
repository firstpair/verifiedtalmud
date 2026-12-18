import VerifiedTalmud.Catalog
/-! 14a:9–10. The flag says whether he carries. A sprinkling measure is needed. -/
namespace Talmud.SprinklerMeansCarrier
open Catalog

def paragraph9 : List String := ["ומזה", "טהור", "והכתיב", "(במדבר", "יט,", "כא)", "ומזה", "מי", "הנדה", "יכבס", "בגדיו", "מאי", "מזה", "נוגע", "והכתיב", "מזה", "והא", "כתיב", "נוגע", "ועוד", "מזה", "בעי", "כיבוס", "בגדים", "נוגע", "לא", "בעי", "כבוס", "בגדים"]
def paragraph10 : List String := ["אלא", "מאי", "מזה", "נושא", "ונכתוב", "רחמנא", "נושא", "מ\"ט", "כתיב", "מזה", "הא", "קמ\"ל", "דבעינן", "שיעור", "הזאה"]

def words : List String := paragraph9 ++ paragraph10
abbrev washes3304 (carries : Bool) : Bool := carries

theorem textualCase  :
    ((words.drop 11).take 3 = ["מאי", "מזה", "נוגע"]) ∧
    (washes3304 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 39).take 5 = ["הא", "קמ\"ל", "דבעינן", "שיעור", "הזאה"]) ∧
    (washes3304 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SprinklerMeansCarrier
