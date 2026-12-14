import VerifiedTalmud.Catalog
/-! 8:3:5. A true flag marks the student. Each flag records whether a mule’s dam was a mare. -/
namespace Talmud.MulesOneKind
open Catalog

def words : List String := ["רִבִּי", "יִצְחָק", "בַּר", "נַחְמָן", "בְּשֵׁם", "רִבִּי", "הוֹשַׁעְיָה", "הֲלָכָה", "כְדִבְרֵי", "הַתַּלְמִיד.", "דִּבְרֵי", "חֲכָמַים", "כָּל", "מִין", "פִּרְדּוֹת", "אֶחָד."]

abbrev followed (student : Bool) := student
abbrev sameKind (_a _b : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-b-nahman» then decide ((words.drop 1).take 3 = ["יִצְחָק", "בַּר", "נַחְמָן"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 6).take 1 = ["הוֹשַׁעְיָה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yitzhak-b-nahman» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 7).take 3 = ["הֲלָכָה", "כְדִבְרֵי", "הַתַּלְמִיד."]) ∧
    (followed s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yitzhak-b-nahman» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 12).take 4 = ["כָּל", "מִין", "פִּרְדּוֹת", "אֶחָד."]) ∧
    (sameKind a b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.MulesOneKind
