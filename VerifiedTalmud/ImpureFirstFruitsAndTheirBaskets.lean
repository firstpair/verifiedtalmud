import VerifiedTalmud.Catalog
/-! 1:7:4. Outcomes: 0 he scatters them and does not declare, 1 he declares. Fruits that became impure in the court get 0. The flags mark impure first fruits and the priest taking the basket (Deut. 26:4); the baskets still go to the priests. Rebbi Ḥama bar Uqba is linked to rebbi-hamai-b-uqba (רב חמא בר עוקבא). -/
namespace Talmud.ImpureFirstFruitsAndTheirBaskets
open Catalog

def words : List String := ["נִטְמְאוּ", "בָעֲזָרָה", "נוֹפֵץ", "וְאֵינוֹ", "קוֹרֵא.", "רִבִּי", "חָמָא", "בַּר", "עוּקְבָּא", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָה.", "נִטְמְאוּ", "הַבִּכּוּרִים", "הַסַּלִּין", "נִיתָּנִין", "לַכֹּהֲנִים.", "דִּכְתִּיב", "וְלָקַח", "הַכֹּהֵן", "הַטֶּנֶא", "מִיָּדֶךָ."]

abbrev outcome (impureInCourt : Bool) : Nat := if impureInCourt then 0 else 1
abbrev basketsToPriest (impure taken : Bool) : Bool := impure && taken

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hamai-b-uqba» then decide ((words.drop 5).take 4 = ["רִבִּי", "חָמָא", "בַּר", "עוּקְבָּא"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 10).take 4 = ["רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָה."]) else
  false

theorem textualCase  :
    (inPassage «rebbi-hamai-b-uqba» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 0).take 5 = ["נִטְמְאוּ", "בָעֲזָרָה", "נוֹפֵץ", "וְאֵינוֹ", "קוֹרֵא."]) ∧
    (outcome true = 0 ∧ outcome false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i t : Bool) :
    (inPassage «rebbi-hamai-b-uqba» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 14).take 5 = ["נִטְמְאוּ", "הַבִּכּוּרִים", "הַסַּלִּין", "נִיתָּנִין", "לַכֹּהֲנִים."]) ∧
    (basketsToPriest i t = true ↔ (i = true ∧ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases t <;> decide

end Talmud.ImpureFirstFruitsAndTheirBaskets
