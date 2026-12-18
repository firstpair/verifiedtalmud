import VerifiedTalmud.Catalog
import VerifiedTalmud.SpeechForms
/-! 10b:20. The sentence continues at 11a:1 with the emphatic form of speech in Joshua. Apply the following distinction with the direct form present. Test the counterexample developed at 11a:2. The gentle form satisfies the contrast but defeats a universal claim of harshness. -/
namespace Talmud.HamaAsksAboutTheLanguageOfRefuge
open Catalog

def words : List String := ["א\"ר", "חמא", "בר", "חנינא", "מפני", "מה", "נאמרה", "פרשת", "רוצחים"]

abbrev reading1676 := Talmud.SpeechForms.distinction

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 1).take 3 = ["חמא", "בר", "חנינא"]) else
  false

theorem textualCase (h : Prop) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 4).take 5 = ["מפני", "מה", "נאמרה", "פרשת", "רוצחים"]) ∧
    (reading1676 True False h ↔ h) := by
  refine ⟨by decide, ?_⟩
  simp [reading1676,Talmud.SpeechForms.distinction]

theorem consequence  :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 0).take 4 = ["א\"ר", "חמא", "בר", "חנינא"]) ∧
    (reading1676 False True False ∧ ¬Talmud.SpeechForms.universal False True False) := by
  refine ⟨by decide, ?_⟩
  simp [reading1676,Talmud.SpeechForms.distinction,Talmud.SpeechForms.universal]

end Talmud.HamaAsksAboutTheLanguageOfRefuge
