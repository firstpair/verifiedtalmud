import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 6:3:5. Zeira compares proceeds with the hire of a small donkey.
MODEL: compare Huna's purchase test on a common hypothetical fund.
Treat purchase as no cheaper than rental only where explicitly stated.
-/
namespace Talmud.DonkeyCost
open Catalog

def owes (view : Person) (available rent : Nat) :=
  view = «rav-zera» ∧ available < rent

def attribution5 : List String := ["מֵתָה", "אוֹ", "נִשְׁבְּרָה", "חַיָיב", "לְהַעֲמִיד", "לוֹ", "חֲמוֹר.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "בְּשֶׁאָמַר", "לוֹ", "חֲמוֹר", "סְתָם.", "אֲבָל", "אִם", "אָמַר", "לוֹ", "חֲמוֹר", "זֶה", "יְכִיל", "מֵימַר", "לֵיהּ.", "לְדֵין", "בְּעִית", "אַיְיתִי", "לֵיהּ", "קוֹמִין.", "רַב", "הוּנָא", "אָמַר.", "חַיָיב", "לִיטַפֵּל", "בּוֹ", "בְּאוֹתוֹ", "מָקוֹם.", "אָמַר", "רִבִּי", "זֵירָא.", "אִם", "יֵשׁ", "בִּטְפֵילָה", "כְּדֵי", "לִשְׂכּוֹר", "לוֹ", "גַּיְידוֹר", "קָטָן", "אֵינוֹ", "חַיָיב", "לְהַעֲמִיד", "לוֹ", "חֲמוֹר", "אַחֵר.", "וְאִם", "לָאו", "חַיָיב", "לְהַעֲמִיד", "לוֹ", "חֲמוֹר", "אַחֵר.", "אָמַר", "רִבִּי", "הוּנָא.", "אִם", "יֵשׁ", "בִּנְבֵילָה", "כְּדֵי", "לִיקַּח", "גַּיְידוֹר", "קָטָן", "אֵין", "חַיָיב", "לְהַעֲמִיד", "לוֹ", "חֲמוֹר", "אַחֵר.", "וְאִם", "לָאו", "חַיָיב", "לְהַעֲמִיד", "לוֹ", "חֲמוֹר", "אַחֵר."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution5.drop 7).take 3 = ["רִבִּי", "יוֹחָנָן", "אָמַר."]) else
  if p = «rav-huna» then decide ((attribution5.drop 28).take 3 = ["רַב", "הוּנָא", "אָמַר."]) else
  false

theorem dispute (v r p : Nat) (cost : r ≤ p) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rav-huna» = true) ∧
    (¬(owes «rav-zera» v r ↔ v < p) ↔ r ≤ v ∧ v < p) := by
  refine ⟨by decide, ?_⟩
  simp [owes]
  omega

theorem sameTest (r p : Nat) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rav-huna» = true) ∧
    ((∀ v, owes «rav-zera» v r ↔ v < p) ↔ r = p) := by
  refine ⟨by decide, ?_⟩
  simp [owes]
  constructor
  · intro h
    have a := h r
    have b := h p
    omega
  · intro h v
    omega

theorem recoverRent (r n : Nat) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rav-huna» = true) ∧
    ((owes «rav-zera» n r ∧ ¬owes «rav-zera» (n+1) r) ↔ r = n+1) := by
  refine ⟨by decide, ?_⟩
  simp [owes]
  omega

end Talmud.DonkeyCost
