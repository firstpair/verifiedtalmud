import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:1:4. Compare the reported service and the corrected arrangement, with the three supports treated as a particular recipe. -/
namespace Talmud.StoveStones
open Catalog

def procedure (p : Person) (cleared : Prop) (supports : Nat) :=
  cleared ∧ ((p = «rebbi-joshua-b-the-circumciser» ∧ supports = 0) ∨ (p = «rav-zera» ∧ supports = 3))

def attribution4 : List String := ["רִבִּי", "יוֹשׁוּעַ", "בַּר", "גִּיזוּרָה", "הֲוָה", "מְשַׁמֵּשׁ", "קוֹמֵי", "רִבִּי", "זְעִירָה", "וַהֲוָה", "מְעַיֵיל", "קוֹמוֹי", "תַבְשִׁילִין", "רוֹתְחִין.", "אֲמַר", "לֵיהּ.", "הֵיךְ", "אִיתְעֲבִידָא.", "אֲמַר", "לֵיהּ.", "גְּרִיף", "תִּיפָיָיא", "וִיהַב", "בְּגַוָּהּ.", "אֲמַר", "לֵיהּ.", "לָא", "תְהִי", "עֲבִיד", "כֵּן", "אֶלָּא", "גְּרִיף", "תִּיפָיָיא", "וִיהַב", "תְּלָתָא", "כֵיפִין", "וְרָמֵי", "עֲלֵיהוֹן."]

def participant (p : Person) : Bool :=
  if p = «rebbi-joshua-b-the-circumciser» then decide ((attribution4.drop 0).take 4 = ["רִבִּי", "יוֹשׁוּעַ", "בַּר", "גִּיזוּרָה"]) else
  if p = «rav-zera» then decide ((attribution4.drop 7).take 2 = ["רִבִּי", "זְעִירָה"]) else
  false

theorem correction (c : Prop) (n : Nat) :
    procedure «rebbi-joshua-b-the-circumciser» c n ↔ procedure «rav-zera» c (n + 3) := by
  have h : «rebbi-joshua-b-the-circumciser» ≠ «rav-zera» := by decide
  simp [procedure,h,Ne.symm h]

theorem commonStep (p : Person) (n : Nat) : (participant «rebbi-joshua-b-the-circumciser» = true ∧
     participant «rav-zera» = true) ∧
    (¬ procedure p False n) := by
  refine ⟨by decide, ?_⟩
  simp [procedure]

end Talmud.StoveStones
