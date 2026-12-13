import VerifiedTalmud.Catalog
/-! 2:5:6. Rav’s reported explanation supplies heavenly sanctification whenever the earthly court has not acted. For a fixed earthly decision, that conditional is exactly what guarantees that at least one court acts. No. Both a policy that acts only when needed and one that always acts satisfy the conditional. Adding the requirement of no duplication determines the first policy uniquely. -/
namespace Talmud.RavAndTheTwoCourtsOfTheNewMoon
open Catalog

def words : List String := ["רִבִּי", "בָּא", "בַּר", "זַבְדָּא", "בְשֵׁם", "רַב.", "טַעֲמָא", "דְּרִבִּי", "לָ‍עְזָר", "בֵּירִבִּי", "צָדוֹק.", "כֵּיוָן", "שֶׁבֵּית", "דִּין", "שֶׁלְּמַעֲלָן", "רוֹאִין", "שֶׁאֵין", "בֵּית", "דִּין", "שֶׁלְּמַטָּן", "מְקַדְּשִׁין", "אוֹתוֹ", "הֵן", "מְקַדְּשִׁין", "אוֹתוֹ."]

def complete (earth heaven : Bool) := earth || heaven

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-zavida» then decide ((words.drop 0).take 4 = ["רִבִּי", "בָּא", "בַּר", "זַבְדָּא"]) else
  if p = «rav» then decide ((words.drop 5).take 1 = ["רַב."]) else
  false

theorem textualCase (e h : Bool) :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rav» = true ∧
     (words.drop 16).take 6 = ["שֶׁאֵין", "בֵּית", "דִּין", "שֶׁלְּמַטָּן", "מְקַדְּשִׁין", "אוֹתוֹ"] ∧
     (words.drop 22).take 3 = ["הֵן", "מְקַדְּשִׁין", "אוֹתוֹ."]) ∧
    ((e = false → h = true) ↔ complete e h = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases h <;> decide

theorem consequence  :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rav» = true ∧
     (words.drop 11).take 5 = ["כֵּיוָן", "שֶׁבֵּית", "דִּין", "שֶׁלְּמַעֲלָן", "רוֹאִין"] ∧
     (words.drop 16).take 6 = ["שֶׁאֵין", "בֵּית", "דִּין", "שֶׁלְּמַטָּן", "מְקַדְּשִׁין", "אוֹתוֹ"]) ∧
    ((∃ f g : Bool → Bool, (∀ e, complete e (f e) = true ∧ complete e (g e) = true) ∧ f true ≠ g true) ∧ (∀ f : Bool → Bool, (∀ e, complete e (f e) = true ∧ (e && f e) = false) → f = Bool.not)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨⟨Bool.not,fun _ => true,by decide,by decide⟩, ?_⟩; intro f h; funext e; cases e
  · simpa [complete] using h false
  · simpa [complete] using h true

end Talmud.RavAndTheTwoCourtsOfTheNewMoon
