import VerifiedTalmud.Catalog
/-! 4:6:1. Use the next paragraph’s analogy requiring both a monetary demand and an existing right. Both status cases fail the first test regardless of whose status is alleged. This test gives a necessary condition. Isolate one objection about an injury claim. In the stated contrast Meir allows payment together with the corporal sanction and ben Lakish excludes that combination. Payment remains a separate test from liability for a witness’s oath. -/
namespace Talmud.TestimonyAndAnExistingClaim
open Catalog

def words : List String := ["משנה:", "מַשְׁבִּיעַ", "אֲנִי", "עֲלֵיכֶם", "אִם", "לֹא", "תָבוֹאוּ", "וּתְעִידוּנִי", "שֶׁאֲנִי", "כֹהֵן", "שֶׁאֲנִי", "לֵוִי", "שֶׁאֵינִי", "בֶן", "גְּרוּשָׁה", "שֶׁאֵינִי", "בֶן", "חֲלוּצָה", "שֶׁאִישׁ", "פְּלוֹנִי", "כֹהֵן", "שֶׁאִישׁ", "פְּלוֹנִי", "לֵוִי", "שֶׁאֵינוֹ", "בֶן", "גְרוּשָׁה", "שֶׁאֵינוֹ", "בֶן", "חֲלוּצָה", "שֶׁאָנַס", "אִישׁ", "פְּלוֹנִי", "וּפִתָּה", "אֶת", "בִּתּוֹ", "וְשֶׁחָבַל", "בִּי", "בְנִי", "וְשֶׁחָבַל", "בִּי", "חֲבֵרִי", "וְשֶׁהִדְלִיק", "גְּדִישִׁי", "בַשַּׁבָּת", "הֲרֵי", "אֵילּוּ", "פְטוּרִין:"]
def context4s6p3 : List String := ["מַשְׁבִּיעַ", "אֲנִי", "עֲלֵיכֶם", "וכול׳.", "לֵית", "הָדָא", "פְלִיגָא", "עַל", "רֵישׁ", "לָקִישׁ", "דְּאָמַר.", "אֵין", "מָמוֹן", "אֵצֶל", "מַכּוֹת.", "פָּתַר", "לָהּ", "כְּרִבִּי", "מֵאִיר", "דְּאָמַר.", "לוֹקֶה", "וּמְשַׁלֵּם.", "מִכָּל", "מָקוֹם", "לֹא", "הִפְסִידוֹ", "מָמוֹן.", "כֵּיוָן", "דְּלָא", "הֲוָה", "בָעֵי", "מִיתַּן", "לֵיהּ", "וְלָא", "יְהַב", "לֵיהּ", "כְּמִי", "שֶׁהִפְסִידוֹ", "מָמוֹן."]
def context4s6p2 : List String := ["הלכה:", "מַשְׁבִּיעַ", "אֲנִי", "עֲלֵיכֶם", "כול׳.", "מַשְׁבִּיעַ", "אֲנִי", "עֲלֵיכֶם", "כול׳.", "נֶפֶשׁ", "כִּי", "תֶחֱטָא", "נֶפֶשׁ", "כִּי", "תֶחֱטָא", "לִגְזֵירָה", "שָׁוָה.", "מַה", "נֶפֶשׁ", "כִּי", "תֶחֱטָא", "שֶׁנֶּאֱמַר", "לְהַלָּן", "תְּבִיעַת", "מָמוֹן", "וְיֵשׁ", "לוֹ.", "אַף", "נֶפֶשׁ", "כִּי", "תֶחֱטָא", "שֶׁנֶּאֱמַר", "לְהַלָּן", "כָּאן", "תְּבִיעַת", "מָמוֹן", "וְיֵשׁ", "לוֹ."]


def claim (property alreadyHis : Bool) := property && alreadyHis
def payment (both punishment : Bool) := both || !punishment

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((context4s6p3.drop 8).take 3 = ["רֵישׁ", "לָקִישׁ", "דְּאָמַר."]) else
  if p = «rabbi-meir» then decide ((context4s6p3.drop 17).take 3 = ["כְּרִבִּי", "מֵאִיר", "דְּאָמַר."]) else
  false

theorem status (s m : Bool) :
    ((context4s6p2.drop 23).take 4 = ["תְּבִיעַת", "מָמוֹן", "וְיֵשׁ", "לוֹ."] ∧
     (words.drop 8).take 10 = ["שֶׁאֲנִי", "כֹהֵן", "שֶׁאֲנִי", "לֵוִי", "שֶׁאֵינִי", "בֶן", "גְּרוּשָׁה", "שֶׁאֵינִי", "בֶן", "חֲלוּצָה"] ∧
     (words.drop 18).take 6 = ["שֶׁאִישׁ", "פְּלוֹנִי", "כֹהֵן", "שֶׁאִישׁ", "פְּלוֹנִי", "לֵוִי"] ∧
     (words.drop 45).take 3 = ["הֲרֵי", "אֵילּוּ", "פְטוּרִין:"]) ∧
    (claim false s = claim false (!s) ∧ (claim m s = true ↔ m = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

theorem combinedSanctions (p : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-meir» = true ∧
     (context4s6p3.drop 11).take 4 = ["אֵין", "מָמוֹן", "אֵצֶל", "מַכּוֹת."] ∧
     (context4s6p3.drop 20).take 2 = ["לוֹקֶה", "וּמְשַׁלֵּם."] ∧
     (words.drop 36).take 12 = ["וְשֶׁחָבַל", "בִּי", "בְנִי", "וְשֶׁחָבַל", "בִּי", "חֲבֵרִי", "וְשֶׁהִדְלִיק", "גְּדִישִׁי", "בַשַּׁבָּת", "הֲרֵי", "אֵילּוּ", "פְטוּרִין:"]) ∧
    ((payment true p ≠ payment false p ↔ p = true) ∧ (claim true (payment false p) = true ↔ p = false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TestimonyAndAnExistingClaim
