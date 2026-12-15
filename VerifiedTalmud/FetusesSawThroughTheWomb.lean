import VerifiedTalmud.Catalog
/-! 31a:1–2. The first flag marks a fetus still in its mother’s womb, the second that it could see. “From the source of Israel” includes even the fetuses in the womb, who saw and blessed God. The first flag marks a fetus in the womb, the second that the womb became like luminous crystal. Rabbi Tanḥum says it did, so they saw; without that a fetus could not see. Plain Rabbi Tanḥum is the Amora rabbi-tanchum. -/
namespace Talmud.FetusesSawThroughTheWomb
open Catalog

def paragraph1 : List String := ["(תהלים", "סח,", "כז)", "במקהלות", "ברכו", "אלהים", "ה'", "ממקור", "ישראל"]
def paragraph2 : List String := ["(והא", "לא", "חזו", "אמר", "רבי", "תנחום", "כרס", "נעשה", "להן", "כאספקלריא", "המאירה", "וראו)"]

def words : List String := paragraph1 ++ paragraph2
abbrev blessed (inWomb sawThrough : Bool) : Bool := !inWomb || sawThrough
abbrev sees (inWomb crystal : Bool) : Bool := !inWomb || crystal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tanchum» then decide ((words.drop 13).take 2 = ["רבי", "תנחום"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-tanchum» = true ∧
     (words.drop 3).take 3 = ["במקהלות", "ברכו", "אלהים"]) ∧
    (blessed true true = true ∧ blessed false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-tanchum» = true ∧
     (words.drop 15).take 4 = ["כרס", "נעשה", "להן", "כאספקלריא"]) ∧
    (sees true c = c ∧ sees false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.FetusesSawThroughTheWomb
