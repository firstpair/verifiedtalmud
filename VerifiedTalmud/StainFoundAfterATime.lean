import VerifiedTalmud.Catalog
/-! 14a:7–8. The first flag selects Rabbi Akiva’s view, the second marks a stain seen beforehand. The first view counts back a full day for pure things but spares him. Where she saw a stain. -/
namespace Talmud.StainFoundAfterATime
open Catalog

def paragraph7 : List String := ["איזהו", "אחר", "זמן", "כדי", "שתרד", "מן", "המטה", "ותדיח", "פניה", "ואח\"כ", "מטמאה", "מעת", "לעת", "ואינה", "מטמאה", "את", "בועלה", "ר\"ע", "אומר", "אף", "מטמאה", "את", "בועלה"]
def paragraph8 : List String := ["מודים", "חכמים", "לרבי", "עקיבא", "ברואה", "כתם", "שמטמאה", "את", "בועלה"]

def words : List String := paragraph7 ++ paragraph8
abbrev defilesPartner (akiva sawStain : Bool) := akiva || sawStain

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 25).take 2 = ["לרבי", "עקיבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 10).take 7 = ["מטמאה", "מעת", "לעת", "ואינה", "מטמאה", "את", "בועלה"]) ∧
    (defilesPartner false false = false ∧ defilesPartner true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 23).take 9 = ["מודים", "חכמים", "לרבי", "עקיבא", "ברואה", "כתם", "שמטמאה", "את", "בועלה"]) ∧
    (defilesPartner false s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.StainFoundAfterATime
