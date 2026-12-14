import VerifiedTalmud.Catalog
/-! 23a:1–2. The first flag marks a tree planted for the public, the second Rabbi Yehuda’s view. He exempts it; the first tanna includes it. “And you shall plant” and “to you” each include the public, and an inclusion after an inclusion only excludes. A tree planted by an individual is subject to orla on both views. -/
namespace Talmud.OrlaOfATreePlantedForThePublic
open Catalog

def paragraph1 : List String := ["לרבים", "רבי", "יהודה", "אומר", "להוציא", "את", "הנטוע", "לרבים"]
def paragraph2 : List String := ["מאי", "טעמא", "דתנא", "קמא", "דכתיב", "ונטעתם", "ליחיד", "משמע", "לרבים", "לא", "משמע", "כתב", "רחמנא", "לכם", "להביא", "את", "הנטוע", "לרבים", "ורבי", "יהודה", "ונטעתם", "משמע", "בין", "לרבים", "בין", "ליחיד", "ולכם", "בין", "יחיד", "בין", "רבים", "משמע", "הוי", "רבוי", "אחר", "רבוי", "ואין", "רבוי", "אחר", "רבוי", "אלא", "למעט"]

def words : List String := paragraph1 ++ paragraph2
abbrev orlaApplies (publicTree yehudaView : Bool) := !publicTree || !yehudaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 4 = ["רבי", "יהודה", "אומר", "להוציא"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 4 = ["להוציא", "את", "הנטוע", "לרבים"]) ∧
    (orlaApplies true y = !y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 44).take 6 = ["ואין", "רבוי", "אחר", "רבוי", "אלא", "למעט"]) ∧
    (orlaApplies true false = true ∧ orlaApplies false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OrlaOfATreePlantedForThePublic
