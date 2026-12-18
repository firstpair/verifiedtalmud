import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 7:3:8. The same consultation by David is cited for answers to the first and the second question. Bracketed text reverses the order to place Saul's descent before the conditional question.
MODEL: two distinct questions. Compare the first in dependency order and the second in spoken order.
-/
namespace Talmud.KeilahOrder
open Catalog

inductive Query where
  | descent (king : Person)
  | surrender (subject : Person)
  deriving DecidableEq

def written (speaker king : Person) := (Query.surrender speaker, Query.descent king)
def ordered (speaker king : Person) := (Query.descent king, Query.surrender speaker)
def response {α : Type} (first : Bool) (pair : α × α) :=
  if first then pair.1 else pair.2

def attribution8 : List String := ["וְאֵין", "נִשְׁאֲלִין", "שְׁתֵּי", "שְׁאֵילוֹת", "כְּאַחַת.", "אִם", "נִשְׁאֲלוּ.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "מֵשִׁיבוֹ", "עַל", "הָרִאשׁוֹנָה", "וְאֵין", "מֵשִׁיבוֹ", "עַל", "הַשְּׁנִיָיה.", "וְאִית", "תַּנָּיֵי", "תַנֵּי.", "מֵשִׁיבוֹ", "עַל", "הַשְּׁנִיָיה", "וְאֵינוֹ", "מֵשִׁיבוֹ", "עַל", "הָרִאשׁוֹנָה.", "וְאִית", "תַּנָּיֵי", "תַנֵּי.", "אֵינוֹ", "מֵשִׁיבוֹ", "לֹא", "עַל", "הָרִאשׁוֹנָה", "וְלֹא", "עַל", "הַשְּׁנִיָיה.", "מָאן", "דָּאָמַר.", "מֵשִׁיבוֹ", "עַל", "הָרִאשׁוֹנָה", "וְאֵינוֹ", "מֵשִׁיבוֹ", "עַל", "הַשְּׁנִיָיה.", "מִן", "הָדָא", "וַיֹּאמֶר", "דָּוִד", "יְי", "אֱלֹהֵי", "יִשְׂרָאֵל", "וגו׳.", "הֲיַסְיגִּרוּנִי", "בַעֲלֵי", "קְעִילָה", "בְיָדוֹ", "וגו׳.", "[הֲיֵרֵד", "שָׁאוּל.", "דָּוִד", "לֹא", "שָׁאַל", "כְּהוֹגֶן.", "לָא", "צוֹרְכָא", "דְלָא.", "הֲיֵרֵד", "שָׁאוּל.", "וְאִם", "יֵרֵד", "יַסְגִּירוּנִי", "בַעֲלֵי", "קְעִילָה", "בְיָדוֹ.]", "מָאן", "דָּאָמַר.", "מֵשִׁיבוֹ", "עַל", "הַשְּׁנִיָיה.", "וְאֵינוֹ", "מֵשִׁיבוֹ", "עַל", "הָרִאשׁוֹנָה.", "מִן", "הָדָא", "וַיֹּאמֶר", "דָּוִד", "הֲיַסְגִּירוּנִי", "בַּעֲלֵי", "קְעִילָה", "אוֹתִי", "וגו׳.", "מָאן", "דָּאָמַר.", "אֵינוֹ", "מֵשִׁיבוֹ", "לֹא", "עַל", "הָרִאשׁוֹנָה", "וְלֹא", "עַל", "הָאַחֲרוֹנָה.", "וַיִּשְׁאַל", "דָּוִד", "בַּיי", "לֵאמֹר", "אֶרְדֹּף", "אַחֲרֵי", "הַגְּדוּד", "הַזֶּה", "הַאַשִּׂיגֶנּוּ.", "דָּוִד", "בִּיקֵּשׁ", "עָלֶיהָ", "רַחֲמִים.", "יְי", "אֱלֹהֵי", "יִשְׂרָאֵל", "הַגֶּד", "נָא", "לְעַבְדֶּךָ.", "תֵּדַע", "לָךְ.", "שֶׁהֲרֵי", "שְׁתַּיִם", "שָׁאַל", "וְהֵשִׁיבוֹ", "שָׁלֹשׁ.", "וַיֹּאמֶר", "רְדוֹף", "כִּי", "הַשֵּׂג", "תַּשִּׂיג", "וְהַצֵּל", "תַּצִּיל.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "הַקּוֹל", "הָיָה", "שׁוֹמֵעַ.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "הַכְּתָב", "בּוֹלֵט.", "מָאן", "דָּאָמַר.", "הַקּוֹל", "הָיָה", "שׁוֹמֵעַ.", "נִיחָא.", "דִּכְתִיב", "וַיִּשְׁמַע", "אֶת", "הַקּוֹל.", "מָאן", "דָּאָמַר.", "הַכְּתָב", "הָיָה", "בוֹלֵט.", "וְהָא", "לֵית", "חֶי״ת", "בִּשְׁבָטִים", "וְלֹא", "צַדֵּ״י", "[וְלֹא", "קוּ״ף]", "בִּשְׁבָטִים.", "אַבְרָהָם", "יִצְחָק", "יַעֲקֹב", "כָּתוּב", "עֲלֵיהֶן.", "וְהָא", "לֵית", "טֵי״ת", "בִּשְׁבָטִים.", "כָּל", "אֵלֶּה", "שִׁבְטֵי", "יִשְׂרָאֵל", "הָיָה", "חָקוּק", "עֲלֵיהֶן."]

def participant (p : Person) : Bool :=
  if p = «abraham» then decide ((attribution8.drop 173).take 1 = ["אַבְרָהָם"]) else
  if p = «isaac» then decide ((attribution8.drop 174).take 1 = ["יִצְחָק"]) else
  if p = «jacob» then decide ((attribution8.drop 175).take 1 = ["יַעֲקֹב"]) else
  false

theorem observationalEquivalence (first second : Bool) :
    (participant «abraham» = true ∧
     participant «isaac» = true ∧
     participant «jacob» = true) ∧
    (response first (written «king-david» «king-saul») =
      response second (ordered «king-david» «king-saul») ↔ first ≠ second) := by
  refine ⟨by decide, ?_⟩
  cases first <;> cases second <;> simp [written,ordered,response]

theorem noOrderBlindRule :
    (participant «abraham» = true ∧
     participant «isaac» = true ∧
     participant «jacob» = true) ∧
    (¬∃ first, ∀ q, (q = written «king-david» «king-saul» ∨
      q = ordered «king-david» «king-saul») → response first q = .descent «king-saul») := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩
  have a := h _ (Or.inl rfl)
  have b := h _ (Or.inr rfl)
  cases f <;> simp [written,ordered,response] at a b

def lettersAt (offset count : Nat) : List Char :=
  ((attribution8.drop offset).take count).flatMap String.toList

theorem excess (answered : Query → Prop)
    (only : ∀ q, answered q → q = .descent «king-saul» ∨ q = .surrender «king-david»)
    (a b c : Query) (ha : answered a) (hb : answered b) (hc : answered c) :
    (participant «abraham» = true ∧
     participant «isaac» = true ∧
     participant «jacob» = true ∧
     'ח' ∈ lettersAt 173 3 ∧ 'צ' ∈ lettersAt 173 3 ∧ 'ק' ∈ lettersAt 173 3 ∧
     'ט' ∉ lettersAt 173 3 ∧ 'ט' ∈ lettersAt 182 4) ∧
    (a=b ∨ a=c ∨ b=c) := by
  refine ⟨by decide, ?_⟩
  grind

end Talmud.KeilahOrder
