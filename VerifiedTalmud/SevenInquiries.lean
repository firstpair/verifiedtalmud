import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SevenInquiries
open Catalog
set_option autoImplicit false

def notice (p : Person) (a n : Nat) (w : Prop) := p=«shimon-bar-yochai» ∧ (w ∧ a=n)

def attribution6 : List String := ["תַּנֵּי.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי", "אוֹמֵר.", "עַל", "פִּי", "שְׁנַיִם", "עֵדִים", "יוּמַת", "הַמֵּת.", "[וְכִי]", "הַמֵּת", "מֵת.", "אֶלָּא", "לְהוֹדִיעוֹ", "בְּאֵי", "זוֹ", "מִיתָה", "מֵת.", "תַּנֵּי.", "רִבִּי", "יוּדָה", "בֵירִבִּי", "אִלְעַאי", "אוֹמֵר.", "וְכִי", "יָזִיד", "אִישׁ", "עַל", "רֵעֵהוּ", "לְהוֹרְגוֹ", "בְעָרְמָה.", "שֶׁיַּעֲרִימוּהוּ", "בְּאֵי", "זוֹ", "מִיתָה", "מֵת."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution6.drop 22).take 4 = ["רִבִּי", "יוּדָה", "בֵירִבִּי", "אִלְעַאי"]) else
  false

theorem specific (a n b : Nat) (w : Prop) (x : notice «shimon-bar-yochai» a n w) (y : a≠b) : (participant «rabbi-yehudah-b-ilai» = true) ∧
    (¬notice «shimon-bar-yochai» b n w ∧ ¬notice «shimon-bar-yochai» a b w) := by
  refine ⟨by decide, ?_⟩
  unfold notice at *
  grind

theorem insufficient (a b : Nat) (h : a≠b) : (participant «rabbi-yehudah-b-ilai» = true) ∧
    (notice «shimon-bar-yochai» a a True ∧ ¬notice «shimon-bar-yochai» a b True ∧ ¬notice «shimon-bar-yochai» a a False) := by
  refine ⟨by decide, ?_⟩
  unfold notice at *
  grind

end Talmud.SevenInquiries
