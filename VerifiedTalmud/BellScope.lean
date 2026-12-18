import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BellScope
open Catalog
set_option autoImplicit false

/- Merge the clothing statement with the adult qualification
   in the reply to the objection against Rabbi Zeira. -/
def combined (neck cloth : Person) (adult garment allowed : Prop) :=
  neck = «rav-zera» ∧ cloth = «rabbi-ila-jerusalem» ∧
    (allowed ↔ garment ∨ ¬adult)

def attribution1 : List String := ["משנה:", "הַבָּנִים", "יוֹצְאִין", "בִּקְשָׁרִים", "וּבְנֵי", "מְלָכִים", "בַּזּוּגִין", "וְכָל", "אָדָם", "אֶלָּא", "שֶׁדִּיבְּרוּ", "חֲכָמִים", "בַּהוֹוֶה:", "יוֹצְאִין", "בְּבֵיצַת", "הַחַרְגּוֹל", "וּבְשֵׁן", "שֶׁל", "שׁוּעָל", "וּבְמַסְמֵר", "הַצָּלוּב", "מִשּׁוּם", "רְפוּאָה", "דִּבְרֵי", "רֵבִּי", "יוֹסֵי.", "וְרִבִּי", "מֵאִיר", "אוֹסֵר", "בַּחוֹל", "מִשּׁוּם", "דַּרְכֵי", "הָאֱמוֹרִי:"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((attribution1.drop 24).take 2 = ["רֵבִּי", "יוֹסֵי."]) else
  if p = «rabbi-meir» then decide ((attribution1.drop 26).take 2 = ["וְרִבִּי", "מֵאִיר"]) else
  false

theorem excluded (a g p : Prop) (h : combined «rav-zera» «rabbi-ila-jerusalem» a g p) :
    (participant «rabbi-yose-b-chalafta» = true ∧
     participant «rabbi-meir» = true) ∧
    (¬p ↔ a ∧ ¬g) := by
  refine ⟨by decide, ?_⟩
  unfold combined at h
  grind

theorem age_matters (g x y : Prop)
    (adult : combined «rav-zera» «rabbi-ila-jerusalem» True g x)
    (child : combined «rav-zera» «rabbi-ila-jerusalem» False g y) :
    (participant «rabbi-yose-b-chalafta» = true ∧
     participant «rabbi-meir» = true) ∧
    ((x ↔ y) ↔ g) := by
  refine ⟨by decide, ?_⟩
  unfold combined at adult child
  grind

theorem wealth_invariant (a g : Prop) (R : Bool → Prop)
    (h : ∀ rich, combined «rav-zera» «rabbi-ila-jerusalem» a g (R rich)) :
    (participant «rabbi-yose-b-chalafta» = true ∧
     participant «rabbi-meir» = true) ∧
    (R true ↔ R false) := by
  refine ⟨by decide, ?_⟩
  exact (h true).2.2.trans (h false).2.2.symm

end Talmud.BellScope
