import VerifiedTalmud.Catalog
/-! 62b:14–15. He relented because he saw a merit while the angel was destroying; the first flag marks seeing it. Rav says Jacob, Shmuel the ashes of Isaac; on either view a merit was seen. -/
namespace Talmud.WhatGodSawAndStayedThePlague
open Catalog

def paragraph14 : List String := ["(דברי", "הימים", "א", "כא,", "טו)", "ובהשחית", "ראה", "ה'", "וינחם", "מאי", "ראה"]
def paragraph15 : List String := ["אמר", "רב", "ראה", "יעקב", "אבינו", "דכתיב", "(בראשית", "לב,", "ג)", "ויאמר", "יעקב", "כאשר", "ראם", "ושמואל", "אמר", "אפרו", "של", "יצחק", "ראה", "שנאמר", "(בראשית", "כב,", "ח)", "אלהים", "יראה", "לו", "השה"]

def words : List String := paragraph14 ++ paragraph15
abbrev relents (sawMerit destroying : Bool) := sawMerit && destroying
abbrev sawMerit (jacob isaacsAshes : Bool) := jacob || isaacsAshes

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 11).take 3 = ["אמר", "רב", "ראה"]) else
  if p = «jacob» then decide ((words.drop 14).take 2 = ["יעקב", "אבינו"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 24).take 2 = ["ושמואל", "אמר"]) else
  if p = «isaac» then decide ((words.drop 27).take 2 = ["של", "יצחק"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «jacob» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «isaac» = true ∧
     (words.drop 8).take 3 = ["וינחם", "מאי", "ראה"]) ∧
    (relents true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (j a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «jacob» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «isaac» = true ∧
     (words.drop 26).take 4 = ["אפרו", "של", "יצחק", "ראה"]) ∧
    (sawMerit j true = true ∧ sawMerit true a = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases a <;> decide

end Talmud.WhatGodSawAndStayedThePlague
