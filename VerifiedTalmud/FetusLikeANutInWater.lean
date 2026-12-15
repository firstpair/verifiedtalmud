import VerifiedTalmud.Catalog
/-! 31a:1–2. The first flag marks that gozi denotes an oath, as in “cut off [gozi] your hair” (Jeremiah 7:29), the second the time of leaving the womb. “You are He Who took me out [gozi] of my mother’s womb” then speaks of an oath at birth. The first flag marks a finger pressing on it, the second that it lies in a basin of water. Like a nut in a basin it floats, and when pressed it sinks this way or that. Plain Rabbi Elazar is the Amora rabbi-elazar-b-pedat. -/
namespace Talmud.FetusLikeANutInWater
open Catalog

def paragraph1 : List String := ["מאי", "קרא", "(תהלים", "עא,", "ו)", "ממעי", "אמי", "אתה", "גוזי", "מאי", "משמע", "דהאי", "גוזי", "לישנא", "דאשתבועי", "הוא", "דכתיב", "(ירמיהו", "ז,", "כט)", "גזי", "נזרך", "והשליכי"]
def paragraph2 : List String := ["ואמר", "רבי", "אלעזר", "למה", "ולד", "דומה", "במעי", "אמו", "לאגוז", "מונח", "בספל", "של", "מים", "אדם", "נותן", "אצבעו", "עליו", "שוקע", "לכאן", "ולכאן"]

def words : List String := paragraph1 ++ paragraph2
abbrev sworn (goziIsOath fromWomb : Bool) : Bool := goziIsOath && fromWomb
abbrev floats (pressed inBasin : Bool) : Bool := inBasin && !pressed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 24).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 20).take 3 = ["גזי", "נזרך", "והשליכי"]) ∧
    (sworn true w = w ∧ sworn false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 31).take 5 = ["לאגוז", "מונח", "בספל", "של", "מים"]) ∧
    (floats false b = b ∧ floats true b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FetusLikeANutInWater
