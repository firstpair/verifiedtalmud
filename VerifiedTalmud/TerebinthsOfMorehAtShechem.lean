import VerifiedTalmud.Catalog
/-! 7:3:1. The first flag marks a place called the terebinths of Moreh, the second the analogy between the two verses. The verse about Abram places the terebinth of Moreh at Shechem. The flags are as before. The terebinths of Moreh in Deuteronomy are also at Shechem, by the analogy; without that name the analogy does not apply. -/
namespace Talmud.TerebinthsOfMorehAtShechem
open Catalog

def words : List String := ["משנה:", "בְּרָכוֹת", "וּקְלָלוֹת", "כֵּיצַד.", "כֵּיוָן", "שֶׁעָבְרוּ", "יִשְׂרָאֵל", "אֶת", "הַיַּרְדֵּן", "וּבָאוּ", "אֶל", "הַר", "גְּרִיזִים", "וְאֶל", "הַר", "עֵיבָל", "שֶׁבְּשׁוֹמְרוֹן", "שֶׁבְּצַד", "שְׁכֶם", "שֶׁאֵצֶל", "אֵילוֹנֵי", "מוֹרֶה", "שֶׁנֶּאֱמַר", "הֲלֹא", "הֵמָּה", "בְּעֵבֶר", "הַיַּרְדֵּן", "וגו׳", "וּלְהַלָּן", "הוּא", "אוֹמֵר", "וַיַּעֲבֹר", "אַבְרָם", "בָּאָרֶץ", "עַד", "מְקוֹם", "שְׁכֶם", "עַד", "אֵלוֹן", "מוֹרֶה", "מָה", "הָאֵלוֹן", "מוֹרֶה", "הָאָמוּר", "לְהַלָּן", "שְׁכֶם", "אַף", "אֵלוֹנֵי", "מוֹרֶה", "הָאָמוּר", "כָּאן", "שְׁכֶם."]

abbrev locatedAtShechem (namedMoreh analogy : Bool) : Bool := namedMoreh && analogy

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 31).take 2 = ["וַיַּעֲבֹר", "אַבְרָם"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abraham» = true ∧
     (words.drop 31).take 6 = ["וַיַּעֲבֹר", "אַבְרָם", "בָּאָרֶץ", "עַד", "מְקוֹם", "שְׁכֶם"]) ∧
    (locatedAtShechem true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «abraham» = true ∧
     (words.drop 46).take 5 = ["אַף", "אֵלוֹנֵי", "מוֹרֶה", "הָאָמוּר", "כָּאן"]) ∧
    (locatedAtShechem false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TerebinthsOfMorehAtShechem
