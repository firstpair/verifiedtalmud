import VerifiedTalmud.Catalog
/-! 11a:7–8. The flags say atonement was effected, the Levites sang, and it was by day. Rabbi Meir learns from the verse that song, like atonement, is indispensable to the service. Rabbi Elazar learns from the same comparison that song, like atonement, is by day. Plain Rabbi Elazar of the Gemara is taken as rabbi-elazar-b-pedat. -/
namespace Talmud.SongIndispensableLikeAtonement
open Catalog

def paragraph7 : List String := ["מ\"ט", "דר'", "מאיר", "דאמר", "קרא", "(במדבר", "ח,", "יט)", "ואתנה", "את", "הלוים", "נתונים", "לאהרן", "ולבניו", "מתוך", "בני", "ישראל", "ולכפר", "על", "בני", "ישראל", "מה", "כפרה", "מעכבת", "אף", "שירה", "מעכבת"]
def paragraph8 : List String := ["ורבנן", "ההוא", "לאידך", "דר'", "אלעזר", "דאמר", "ר\"א", "מה", "כפרה", "ביום", "אף", "שירה", "ביום:"]

def words : List String := paragraph7 ++ paragraph8
abbrev serviceValid (atonement song daytime : Bool) : Bool := atonement && song && daytime

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 2 = ["דר'", "מאיר"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 30).take 2 = ["דר'", "אלעזר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 21).take 6 = ["מה", "כפרה", "מעכבת", "אף", "שירה", "מעכבת"]) ∧
    (serviceValid true s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 34).take 5 = ["מה", "כפרה", "ביום", "אף", "שירה"]) ∧
    (serviceValid true true false = false ∧ serviceValid true true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SongIndispensableLikeAtonement
