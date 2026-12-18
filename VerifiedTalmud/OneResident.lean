import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OneResident
open Catalog
set_option autoImplicit false

/- A sufficient case from the alleyway report, no converse. -/
def covered (p : Person) (residents others : Nat) :=
  p = «rabbi-yochanan-b-napacha» ∧ residents = others + 1

def attribution6 : List String := ["רִבִּי", "זְעוּרָה", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "מָבוֹי", "שֶׁכּוּלּוֹ", "גוֹיִם", "וְיִשְׂרָאֵל", "אֶחָד", "דָּר", "בְּתוֹכוֹ.", "וְנָפְלָה", "בוֹ", "מַפּוֹלֶת.", "מְפַקְּחִין", "עָלָיו", "בִּשְׁבִיל", "יִשְׂרָאֵל", "שֶׁלְשָׁם.", "עַד", "אֵיכָן.", "תְּרֵין", "אֲמוֹרִין.", "חַד", "אָמַר.", "עַד", "חוֹטְמוֹ.", "וְחוֹרָנָה", "אָמַר.", "עַד", "טִיבּוּרוֹ.", "מָאן", "דְּאָמַר.", "עַד", "חוֹטְמוֹ.", "בָּהוּא", "דַהֲוָה", "קַיָים.", "וּמָאן", "דְּאָמַר.", "עַד", "טִיבּוּרוֹ.", "בָּהוּא", "דַהֲוָה", "רָבִין."]

def participant (p : Person) : Bool :=
  if p = «rav-zera» then decide ((attribution6.drop 0).take 2 = ["רִבִּי", "זְעוּרָה"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((attribution6.drop 2).take 2 = ["רִבִּי", "חִיָיה"]) else
  false

theorem no_quota (k : Nat) :
    (participant «rav-zera» = true ∧
     participant «rabbi-chiyya-b-abba» = true) ∧
    (∃ n m, covered «rabbi-yochanan-b-napacha» n m ∧ k * (n-m) < n) := by
  refine ⟨by decide, ?_⟩
  refine ⟨k+1,k,⟨rfl,rfl⟩,?_⟩
  simp

theorem minority (n m : Nat) (h : covered «rabbi-yochanan-b-napacha» n m) :
    (participant «rav-zera» = true ∧
     participant «rabbi-chiyya-b-abba» = true) ∧
    (2*(n-m) < n ↔ 2 ≤ m) := by
  refine ⟨by decide, ?_⟩
  have := h.2
  omega

theorem more_neighbors (n m k : Nat) (h : covered «rabbi-yochanan-b-napacha» n m) :
    (participant «rav-zera» = true ∧
     participant «rabbi-chiyya-b-abba» = true) ∧
    (covered «rabbi-yochanan-b-napacha» (n+k) (m+k) ∧ n+k-(m+k)=1) := by
  refine ⟨by decide, ?_⟩
  have := h.2
  exact ⟨⟨rfl,by omega⟩,by omega⟩

end Talmud.OneResident
