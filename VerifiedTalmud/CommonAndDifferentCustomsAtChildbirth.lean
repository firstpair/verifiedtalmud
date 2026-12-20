import VerifiedTalmud.Catalog
/-! 18:3:6. Compare the wording about circumcision in the Mishnah with the corrected reference to childbirth. Take membership in each of the two classes as independent. This is a comparison of text alone. Encode the alternatives presented for wealthy and poor households as distinct beginnings with one shared endpoint. Treat this as a description of the text’s customs. -/
namespace Talmud.CommonAndDifferentCustomsAtChildbirth
open Catalog

def words : List String := ["כֵּינִי", "מַתְנִיתָא.", "וְכָל", "צוֹרְכֵי", "חַיָיה", "נַעֲשִׂין", "בַּשַּׁבָּת.", "תַּנֵּי.", "הַשִּׁילִיָא", "הַזֹּאת", "בַּשַּׁבָּת", "עֲשִׁירִין", "טוֹמְנִין", "אוֹתָן", "בַּשֶּׁמֶן.", "וְהָעֲנִיִים", "טוֹמְנִין", "אוֹתָן", "בְּתֶבֶן", "וָחוֹל.", "אֵילּוּ", "וָאֵילּוּ", "טוֹמְנִין", "אוֹתָן", "בָּאָרֶץ", "כְּדֵי", "לִיתֵּן", "עֵרָבוֹן", "לָאָרֶץ."]
def context18s3p1 : List String := ["משנה:", "אֵין", "מְיַילְּדִין", "אֶת", "הַבְּהֵמָה", "בְּיוֹם", "טוֹב", "אֲבָל", "מְסַעֲדִין.", "וּמְיַילְּדִין", "אֶת", "הָאִשָּׁה", "בַּשַּׁבָּת", "וְקוֹרִין", "לָהּ", "חֲכָמָה", "מִמָּקוֹם", "לְמָקוֹם", "וּמְחַלְּלִין", "עָלֶיהָ", "אֶת", "הַשַּׁבָּת.", "וְקוֹשְׁרִים", "אֶת", "הַטִּיבּוּר.", "רִבִּי", "יוֹסֵי", "אוֹמֵר", "אַף", "חוֹתְכִין.", "וְכָל", "צָרְכֵי", "מִילָה", "עוֹשִׂין", "בַּשַּׁבָּת:"]
def context18s3p5 : List String := ["וְקוֹשְׁרִים", "אֶת", "הַטִּיבּוּר.", "כְּהָדָא", "אַמְתֵּיהּ", "דְּבַר", "קַפָּרָא", "נַפְקָא", "מְיַילְּדָה", "בַשַּׁבָּת.", "אֲתַת", "וּשְׁאָלַת", "לְרִבִּי.", "אֲמַר", "לָהּ.", "אֲזַלוֹן", "וּשְׁאָלוּן", "לַחַיְיתָא.", "אָמְרָה", "לֵיהּ.", "לֵיכָּא", "חַיָיא.", "אֲמַר", "לָהּ.", "זִילִי", "עִיבִידִי", "כְמִנְהָגָךְ.", "אָמְרָה", "לֵיהּ.", "לֵיכָּא", "מִנְהָג.", "אֲמַר", "לָהּ.", "אֵיזִילִי", "חַתִּיךְ.", "כְּרִבִּי", "יוֹסֵי."]


inductive Medium where
  | oil | strawAndSand | earth
  deriving DecidableEq
def practice (rich : Bool) : List Medium := [if rich then .oil else .strawAndSand, .earth]
def scope (birth circumcision : Bool) := (birth, circumcision)

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((context18s3p5.drop 4).take 3 = ["אַמְתֵּיהּ", "דְּבַר", "קַפָּרָא"]) else
  false

theorem correctedObject (b c : Bool) :
    ((context18s3p1.drop 30).take 5 = ["וְכָל", "צָרְכֵי", "מִילָה", "עוֹשִׂין", "בַּשַּׁבָּת:"] ∧
     (words.drop 0).take 7 = ["כֵּינִי", "מַתְנִיתָא.", "וְכָל", "צוֹרְכֵי", "חַיָיה", "נַעֲשִׂין", "בַּשַּׁבָּת."]) ∧
    ((scope b c).1 ≠ (scope b c).2 ↔ b ≠ c) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

theorem commonEnding (r : Bool) :
    (inPassage «bar-kappara» = true ∧
     (words.drop 8).take 7 = ["הַשִּׁילִיָא", "הַזֹּאת", "בַּשַּׁבָּת", "עֲשִׁירִין", "טוֹמְנִין", "אוֹתָן", "בַּשֶּׁמֶן."] ∧
     (words.drop 15).take 5 = ["וְהָעֲנִיִים", "טוֹמְנִין", "אוֹתָן", "בְּתֶבֶן", "וָחוֹל."] ∧
     (words.drop 20).take 9 = ["אֵילּוּ", "וָאֵילּוּ", "טוֹמְנִין", "אוֹתָן", "בָּאָרֶץ", "כְּדֵי", "לִיתֵּן", "עֵרָבוֹן", "לָאָרֶץ."]) ∧
    ((practice r).head? ≠ (practice (!r)).head? ∧ (practice r).drop 1 = [.earth]) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.CommonAndDifferentCustomsAtChildbirth
