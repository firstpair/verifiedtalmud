import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 64a:3–4. Compare Tovi bar Kisna and Taḥalifa bar Avimi in the two adjacent reports. They share the title and the words “said Shmuel”. This edition spells the second patronymic אבימי. Leave its relation to אבדימי open. Use the proposed resolution here only. Keep the betrothal case positive. In the levirate case apply the distinction between his request and hers in Taḥalifa’s report. The next paragraph continues to question the resolution. -/
namespace Talmud.WhoReportedTheTwoRepliesOfShmuel
open Catalog

def paragraph3 : List String := ["אמר", "רב", "טובי", "בר", "קיסנא", "אמר", "שמואל", "כותבין", "אגרת", "מרד", "על", "ארוסה", "ואין", "כותבין", "אגרת", "מרד", "על", "שומרת", "יבם", "מיתיבי", "אחת", "לי", "ארוסה", "ונשואה", "אפילו", "נדה", "אפילו", "חולה", "ואפילו", "שומרת", "יבם"]
def paragraph4 : List String := ["לא", "קשיא", "כאן", "שתבע", "הוא", "כאן", "שתבעה", "היא", "דאמר", "רב", "תחליפא", "בר", "אבימי", "אמר", "שמואל", "תבע", "הוא", "נזקקין", "לו", "תבעה", "היא", "אין", "נזקקין", "לה"]
def words : List String := paragraph3 ++ paragraph4

def first := (paragraph3.drop 1).take 4
def second := (paragraph4.drop 9).take 4
def answer (heRequested awaiting : Bool) := !awaiting || heRequested

def inPassage (p : Person) : Bool :=
  if p = «rav-tovi-b-kisna» then decide ((words.drop 1).take 4 = ["רב", "טובי", "בר", "קיסנא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 2 = ["אמר", "שמואל"]) else
  if p = «rav-tahlifa-bar-avimi» then decide ((words.drop 40).take 4 = ["רב", "תחליפא", "בר", "אבימי"]) else
  false

theorem twoTransmitters :
    (inPassage «rav-tovi-b-kisna» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-tahlifa-bar-avimi» = true ∧
     (words.drop 0).take 19 = ["אמר", "רב", "טובי", "בר", "קיסנא", "אמר", "שמואל", "כותבין", "אגרת", "מרד", "על", "ארוסה", "ואין", "כותבין", "אגרת", "מרד", "על", "שומרת", "יבם"] ∧
     (words.drop 39).take 7 = ["דאמר", "רב", "תחליפא", "בר", "אבימי", "אמר", "שמואל"]) ∧
    (first ≠ second ∧ first.take 1 = second.take 1 ∧ second[3]? = some "אבימי" ∧ second[3]? ≠ some "אבדימי" ∧ (paragraph3.drop 5).take 2 = (paragraph4.drop 13).take 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem whoApplied (h w : Bool) :
    (inPassage «rav-tahlifa-bar-avimi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 20).take 4 = ["אחת", "לי", "ארוסה", "ונשואה"] ∧
     (words.drop 33).take 6 = ["כאן", "שתבע", "הוא", "כאן", "שתבעה", "היא"] ∧
     (words.drop 44).take 11 = ["אמר", "שמואל", "תבע", "הוא", "נזקקין", "לו", "תבעה", "היא", "אין", "נזקקין", "לה"]) ∧
    ((answer h true = answer h false ↔ h = true) ∧ (answer true w ≠ answer false w ↔ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases w <;> decide

end Talmud.WhoReportedTheTwoRepliesOfShmuel
