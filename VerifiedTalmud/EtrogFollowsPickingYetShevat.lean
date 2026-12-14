import VerifiedTalmud.Catalog
/-! 15a:1–2. The view is Rabban Gamliel’s, here taken as Rabban Gamliel of Yavne. It puts the etrog beside vegetables for this purpose. It is like a vegetable only for picking. It remains a tree, and the new year of trees is in Shevat. -/
namespace Talmud.EtrogFollowsPickingYetShevat
open Catalog

def paragraph1 : List String := ["מאן", "שמעת", "ליה", "דאזיל", "בתר", "לקיטה", "ר\"ג", "וקתני", "שבט"]
def paragraph2 : List String := ["אלא", "אי", "אתמר", "הכי", "אתמר", "אמר", "רבה", "בר", "רב", "הונא", "אע\"ג", "דאמר", "רבן", "גמליאל", "אתרוג", "אחר", "לקיטה", "כירק", "ראש", "השנה", "שלו", "שבט"]

def words : List String := paragraph1 ++ paragraph2
abbrev titheByPicking (etrog vegetable : Bool) := etrog || vegetable
abbrev newYearShevat (tree vegetable : Bool) := tree && !vegetable

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 15).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  if p = «rabban-gamliel» then decide ((words.drop 21).take 2 = ["רבן", "גמליאל"]) else
  false

theorem textualCase (e v : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 0).take 6 = ["מאן", "שמעת", "ליה", "דאזיל", "בתר", "לקיטה"]) ∧
    (titheByPicking e v = false ↔ e = false ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases v <;> decide

theorem consequence (t v : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 23).take 8 = ["אתרוג", "אחר", "לקיטה", "כירק", "ראש", "השנה", "שלו", "שבט"]) ∧
    (newYearShevat t v = true ↔ t = true ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases v <;> decide

end Talmud.EtrogFollowsPickingYetShevat
