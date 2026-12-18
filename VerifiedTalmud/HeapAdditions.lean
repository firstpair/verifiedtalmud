import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 3:1:6. Meir bars additional boxes and heaps. The Sages distinguish boxes from heaps.
MODEL: Only increases over the prescribed configuration.
-/
namespace Talmud.HeapAdditions
open Catalog

def permitted (v : Person) (boxes heaps : Nat) :=
  v=«rabbi-meir» ∧ boxes=0 ∧ heaps=0

def attribution6 : List String := ["אָמַר", "רִבִּי", "ירְמְיָה", "בְּפוֹחֵת", "מִן", "הַמַּשְׁפֵּלוֹת", "הָא", "שְׁתַּיִם", "מוּתָּר.", "רִבִּי", "יוֹסֵי", "בָּעֵי.", "אִם", "בְּפָּחוֹת", "מִן", "הַמַּשְׁפֵּלוֹת", "הָא", "שְׁתַּיִם", "אָסוּר.", "אֶלָּא", "כִּי", "נָן", "קַיָימִין", "בְּעוֹשֶׂה", "יוֹתֵר", "מִן", "כְּשִׁיעוּר", "כְּהָדָה", "דְתַנֵּי", "אֵין", "מוֹסִיפִין", "לֹא", "עַל", "הַמַּשְׁפֵּלוֹת", "וְלֹא", "עַל", "הָאַשְׁפָּתוֹת", "דִּבְרֵי", "רִבִּי", "מֵאִיר.", "וַחֲכָמִים", "אוֹמְרִים", "מוֹסִיפִין", "עַל", "הַמַּשְׁפֵּלוֹת", "וְאֵין", "מוֹסִיפִין", "עַל", "הָאַשְׁפָּתוֹת.", "וּמוֹסִיפִין", "עַל", "הַמַּשְׁפֵּלוֹת", "לֹא", "בִכְשִׁיעוּר.", "וְדִכְוָותָהּ", "מוֹצִיאִין", "עַל", "הָאַשְׁפָּתוֹת", "אֲפִילוּ", "בִכְשִׁיעוּר."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((attribution6.drop 0).take 3 = ["אָמַר", "רִבִּי", "ירְמְיָה"]) else
  false

theorem conflict (b h : Nat) :
    (participant «rabbi-yirmeyah» = true) ∧
    ((h=0 ∧ ¬permitted «rabbi-meir» b h) ↔ h=0 ∧ 0<b) := by
  refine ⟨by decide, ?_⟩
  simp [permitted]; omega

theorem aggregate (n : Nat) :
    (participant «rabbi-yirmeyah» = true) ∧
    (((∀ b h, b+h=n → ¬permitted «rabbi-meir» b h) ∧
      (∃ b h, b+h=n ∧ h=0)) ↔ 0<n) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨a,b,h,e,z⟩; specialize a b h e; simp [permitted] at a; omega
  · intro k; exact ⟨by intros; simp [permitted]; omega, n,0,rfl,rfl⟩

end Talmud.HeapAdditions
