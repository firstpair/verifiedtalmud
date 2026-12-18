import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CourtObservers
open Catalog
set_option autoImplicit false

def court (p : Person) (n r : Nat) := p=«rav-zera» ∧ (2≤n ∧ (r=n-2 ∨ r=0))

def attribution3 : List String := ["בֵּית", "דִּין", "[שֶׁרָאוּ]", "אֶת", "הַהוֹרֵג.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "יַעַמְדּוּ", "שְׁנַיִם", "וְיָעִידוּ", "לִפְנֵיהֶם.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "יַעַמְדּוּ", "כוּלָן", "וְיָעִידוּ", "בְּמָקוֹם", "אֶחָד.", "רִבִּי", "יְהוּדָה", "בֶּן", "פָּזִי", "בְשֵׁם", "רִבִּי", "זְעִירָא.", "כְּשֵׁם", "שֶׁהֵן", "חֲלוּקִין", "כָּאן", "כָּךְ", "הֵן", "חֲלוּקִים", "בְּעֵדוּת", "הַחוֹדֶשׁ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-pazi» then decide ((attribution3.drop 20).take 4 = ["רִבִּי", "יְהוּדָה", "בֶּן", "פָּזִי"]) else
  false

theorem difference (n r : Nat) (h : court «rav-zera» n r) (a : 0<r) : (participant «rabbi-yehudah-b-pazi» = true) ∧
    (r+2=n ∧ 2<n) := by
  refine ⟨by decide, ?_⟩
  unfold court at *
  grind

theorem quorum (n q : Nat) (h : 0<q) : (participant «rabbi-yehudah-b-pazi» = true) ∧
    ((∃ r : Nat, court «rav-zera» n r ∧ q≤r) ↔ q+2≤n) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨r,x,y⟩
    unfold court at x
    grind
  · intro k
    exact ⟨n-2,by unfold court <;> grind⟩

end Talmud.CourtObservers
