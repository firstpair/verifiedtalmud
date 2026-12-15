import VerifiedTalmud.Catalog
/-! 3:4:5. He stated the wording “I return to my declaration today”; read literally it would mean declaring twice. The function counts declarations in the uncorrected reading. Does a man declare and declare again? They upheld it as “I have already declared”, a single declaration; the recital was before Rebbi Zeira. -/
namespace Talmud.IHaveAlreadyRecited
open Catalog

def words : List String := ["תַּנֵּי", "חַד", "סָב", "קוֹמֵי", "רִבִּי", "זְעִירָא.", "חוֹזֵר", "לְהִגַּדְתִּי", "הַיּוֹם.", "וְכִי", "יֵשׁ", "אָדָם", "מַגִּיד", "חוֹזֵר", "וּמַגִּיד.", "קִיַימּוּנָהּ", "כְּבָר", "הַגַּדְתִּי."]

abbrev declarations (corrected : Bool) : Nat := if corrected then 1 else 2
abbrev heardBy (p : Person) : Bool := decide (p = «rav-zera»)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 4).take 2 = ["רִבִּי", "זְעִירָא."]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     (words.drop 6).take 3 = ["חוֹזֵר", "לְהִגַּדְתִּי", "הַיּוֹם."]) ∧
    (declarations false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     (words.drop 15).take 3 = ["קִיַימּוּנָהּ", "כְּבָר", "הַגַּדְתִּי."]) ∧
    (heardBy «rav-zera» = true ∧ declarations true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IHaveAlreadyRecited
