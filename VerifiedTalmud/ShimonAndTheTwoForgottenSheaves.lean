import VerifiedTalmud.Catalog
/-! 6:3:7. On Rabbi Shimon’s account, covering excludes the lower sheaf and prior acquisition excludes the upper. If each has only its stated ground, losing one ground changes the treatment of precisely one sheaf. In the stated pair of forgotten sheaves both views exclude the upper one. Only the treatment of the lower sheaf distinguishes the first opinion from Rabbi Shimon. -/
namespace Talmud.ShimonAndTheTwoForgottenSheaves
open Catalog

def words : List String := ["עוֹמֶר", "שֶׁנְּטָלוֹ", "וְהוֹלִיכוֹ", "לְעִיר", "וּנְתָנוֹ", "עַל", "גַּבֵּי", "חֲבֵירוֹ", "וְשָׁכַח", "אֶת", "שְׁנֵיהֶן", "הַתַּחְתּוֹן", "שִׁכְחָה", "וְהָעֶלְיוֹן", "אֵינוֹ", "שִׁכְחָה.", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר", "שְׁנֵיהֶן", "אֵינָן", "שִׁכְחָה", "הַתַּחְתּוֹן", "מִפְּנֵי", "שֶׁהוּא", "מְכוּסֶּה", "וְהָעֶלְיוֹן", "מִפְּנֵי", "שֶׁזָּכָה", "בוֹ.", "רִבִּי", "זְעִירָא", "אוֹמֵר", "בְּזוֹכֵר.", "אֲתִיָא", "דְּרִבִּי", "זְעִירָא", "כְּרִבִּי", "יוֹנָה.", "דְּרִבִּי", "יוֹנָה", "אָמַר", "בְּזוֹכֵר", "אֶת", "הַקַּשִּׁין", "כָּאן", "רִבִּי", "זְעִירָא", "אָמַר", "בְּזוֹכֵר", "אֶת", "הָעֶלְיוֹן."]

def excluded (covered claimed : Bool) := covered || claimed

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 16).take 2 = ["רִבִּי", "שִׁמְעוֹן"]) else
  if p = «rav-zera» then decide ((words.drop 30).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-yonah» then decide ((words.drop 37).take 2 = ["כְּרִבִּי", "יוֹנָה."]) else
  false

theorem textualCase (c a : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 19).take 3 = ["שְׁנֵיהֶן", "אֵינָן", "שִׁכְחָה"] ∧
     (words.drop 22).take 4 = ["הַתַּחְתּוֹן", "מִפְּנֵי", "שֶׁהוּא", "מְכוּסֶּה"] ∧
     (words.drop 26).take 4 = ["וְהָעֶלְיוֹן", "מִפְּנֵי", "שֶׁזָּכָה", "בוֹ."]) ∧
    ((excluded c false ≠ excluded false a) ↔ c ≠ a) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

theorem consequence (upper : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 11).take 5 = ["הַתַּחְתּוֹן", "שִׁכְחָה", "וְהָעֶלְיוֹן", "אֵינוֹ", "שִׁכְחָה."] ∧
     (words.drop 16).take 6 = ["רִבִּי", "שִׁמְעוֹן", "אוֹמֵר", "שְׁנֵיהֶן", "אֵינָן", "שִׁכְחָה"]) ∧
    ((upper ≠ (if upper then excluded false true else excluded true false)) ↔ upper = false) := by
  refine ⟨by decide, ?_⟩
  cases upper <;> decide

end Talmud.ShimonAndTheTwoForgottenSheaves
