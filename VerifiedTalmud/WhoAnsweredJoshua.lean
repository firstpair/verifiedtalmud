import VerifiedTalmud.Catalog
/-! 2:6:1. Who answered Joshua. Hears the blast. -/
namespace Talmud.WhoAnsweredJoshua
open Catalog

def words : List String := ["משנה:", "עַל", "הַשְּׁלִישִׁית", "הוּא", "אוֹמֵר", "מִי", "שֶׁעָנָה", "אֶת", "יְהוֹשֻׁעַ", "בַּגִּלְגָּל", "הוּא", "יַעֲנֶה", "אֶתְכֶם", "וְיִשְׁמַע", "בְּקוֹל", "צַעֲקַתְכֶם", "הַיּוֹם", "הַזֶּה.", "בָּרוּךְ", "אַתָּה", "ה׳", "שׁוֹמֵעַ", "תְּרוּעָה."]

abbrev third4570 : Nat := 3

def inPassage (p : Person) : Bool :=
  if p = «joshua» then decide ((words.drop 8).take 1 = ["יְהוֹשֻׁעַ"]) else
  false

theorem textualCase  :
    (inPassage «joshua» = true ∧
     (words.drop 1).take 9 = ["עַל", "הַשְּׁלִישִׁית", "הוּא", "אוֹמֵר", "מִי", "שֶׁעָנָה", "אֶת", "יְהוֹשֻׁעַ", "בַּגִּלְגָּל"]) ∧
    (third4570 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «joshua» = true ∧
     (words.drop 18).take 5 = ["בָּרוּךְ", "אַתָּה", "ה׳", "שׁוֹמֵעַ", "תְּרוּעָה."]) ∧
    (third4570 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoAnsweredJoshua
