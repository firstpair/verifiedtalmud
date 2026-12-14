import VerifiedTalmud.Catalog
/-! 3:5:3. Five and the one who came last. The flag marks that the bench broke because of all of them together. -/
namespace Talmud.BenchOfFive
open Catalog

def words : List String := ["זֶה", "בָּא", "בְּחָבִיתוֹ", "וְזֶה", "בָּא", "בְקוֹרָתוֹ.", "רִבִּי", "זֵירָא", "בָּעֵי.", "שִׁנּוּ", "וְהִזִּיקוּ", "מַהוּ.", "נִישְׁמְעִינָהּ", "מֵהֲדָא.", "חֲמִשָּׁה", "שֶׁיָּשְׁבוּ", "עַל", "סַפְסָל", "אֶחָד", "וּבָא", "אַחֵר", "וְיָשַׁב", "בּוֹ", "וְנִשְׁבַּר.", "הוּא", "מְשַׁלֵּם", "עַל", "יְדֵי", "כוּלָּן.", "וְאִם", "מִחְמַת", "כּוּלָּן", "נִשְׁבַּר", "כּוּלָּן", "חַיָיבִין."]

abbrev lastPaysAll (brokeByAll : Bool) := !brokeByAll

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 7).take 1 = ["זֵירָא"]) else
  false

theorem textualCase (f : Nat) :
    (inPassage «rav-zera» = true ∧
     (words.drop 14).take 10 = ["חֲמִשָּׁה", "שֶׁיָּשְׁבוּ", "עַל", "סַפְסָל", "אֶחָד", "וּבָא", "אַחֵר", "וְיָשַׁב", "בּוֹ", "וְנִשְׁבַּר."]) ∧
    (f = 5 → f + 1 = 6) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 29).take 6 = ["וְאִם", "מִחְמַת", "כּוּלָּן", "נִשְׁבַּר", "כּוּלָּן", "חַיָיבִין."]) ∧
    (lastPaysAll b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BenchOfFive
