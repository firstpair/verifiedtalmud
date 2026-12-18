import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AlignedIntent
open Catalog
set_option autoImplicit false

def target (p : Person) (h e d : Nat) := p=«rabbi-chiyya» ∧ d=h ∨ p=«shimon-b-chalafta» ∧ d=e

def attribution7 : List String := ["וְאִם", "לָאו", "יְכַוֵּין", "אֶת", "לִבּוֹ", "כְּנֶגֶד", "בֵּית", "קֹדֶשׁ", "הַקֳּדָשִים.", "לְאֵי", "זֶה", "בֵית", "קֹדֶשׁ", "הַקֳּדָשִים.", "רִבִּי", "חִיָיא", "רַבָּא", "כְּנֶגֶד", "קָדְשֵׁי", "הַקֳּדָשִים", "שֶׁל", "מַעְלָן.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "חֲלַפְתָּא", "אָמַר", "כְּנֶגֶד", "בֵּית", "קֹדֶשׁ", "הַקֳּדָשִים", "שֶׁל", "מַטָּן.", "אָמַר", "רִבִּי", "פִּינְחָס", "לָא", "פְלִיגִין", "בֵּית", "קָדְשֵׁי", "הַקֳּדָשִים", "שֶׁלְּמַטָּן", "מְכוּוָּן", "כְּנֶגֶד", "בֵּית", "קָדְשֵׁי", "הַקֳּדָשִים", "שֶׁלְּמַעְלָן.", "מָכוֹן", "לְשִׁבְתְּךָ.", "מְכוּוָּן", "כְּנֶגֶד", "שִׁבְתְּךָ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-pinchas» then decide ((attribution7.drop 34).take 2 = ["רִבִּי", "פִּינְחָס"]) else
  false

theorem common (h e : Nat) : (participant «rabbi-pinchas» = true) ∧
    ((∃ d, target «rabbi-chiyya» h e d ∧ target «shimon-b-chalafta» h e d) ↔ h=e) := by
  refine ⟨by decide, ?_⟩
  have diff : «rabbi-chiyya» ≠ «shimon-b-chalafta» := by decide
  unfold target
  constructor
  · rintro ⟨d,x,y⟩
    grind
  · intro x
    exact ⟨h,by grind⟩

theorem test (h e d k : Nat) (a : target «rabbi-chiyya» h e d) (b : target «shimon-b-chalafta» h e k) : (participant «rabbi-pinchas» = true) ∧
    ((d≠k ↔ h≠e) ∧ (d=k → target «shimon-b-chalafta» h e d)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-chiyya» ≠ «shimon-b-chalafta» := by decide
  unfold target at *
  grind

end Talmud.AlignedIntent
