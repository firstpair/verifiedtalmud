import VerifiedTalmud.Catalog
/-! 1:4:4. Using true for gentiles and false for Samaritans, neither uniform assignment fits the final division of clauses in the response to the challenge to Rabbi Elazar. Once the first clause is assigned to gentiles and the second excludes them, exactly one orientation of the two populations is possible. -/
namespace Talmud.ElazarAndTheTwoClausesInShekalim
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "לָעְזָר.", "מַתְנִיתָא", "בַגּוֹיִם.", "הָא", "בַכּוּתִים", "לֹא.", "וְתַנֵּי", "כֵן.", "אָדָם.", "לְרַבּוֹת", "אֶת", "הַגֵּרִים.", "מִכֶּם.", "לְהוֹצִיא", "אֶת", "הַמְשׁוּמָּדִים.", "מַתְנִיתָא", "פְלִיגָא", "עַל", "רִבִּי", "אֶלְעָזָר.", "אֵין", "מְקַבְּלִין", "מִיָּדָם", "קִינֵּי", "זָבִין", "קִינֵּי", "זָבוֹת", "וְקִינֵּי", "יוֹלְדוֹת.", "וְכִי", "יֵשׁ", "קִינֵּי", "זָבִין", "וְזָבוֹת", "בַגּוֹיִם.", "אֶלָּא", "רֵישָׁא", "בַגּוֹיִם", "וְסֵיפָא", "בַכּוּתִים.", "וְהָא", "כֵינִי.", "רֵישָׁא", "בַגּוֹיִם", "וְסֵיפָא", "בַכּוּתִים."]

def fits (first second : Bool) := first && !second

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["רִבִּי", "לָעְזָר."]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 5 = ["מַתְנִיתָא", "בַגּוֹיִם.", "הָא", "בַכּוּתִים", "לֹא."] ∧
     (words.drop 39).take 4 = ["רֵישָׁא", "בַגּוֹיִם", "וְסֵיפָא", "בַכּוּתִים."]) ∧
    (fits b b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 32).take 6 = ["וְכִי", "יֵשׁ", "קִינֵּי", "זָבִין", "וְזָבוֹת", "בַגּוֹיִם."] ∧
     (words.drop 39).take 4 = ["רֵישָׁא", "בַגּוֹיִם", "וְסֵיפָא", "בַכּוּתִים."]) ∧
    (fits a b = true ↔ a ≠ b ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ElazarAndTheTwoClausesInShekalim
