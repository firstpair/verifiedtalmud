import VerifiedTalmud.Catalog
/-! 4:10:5. Rabbi Pedat varies the wording according to what he heard from his father. The later example concerning Rabbi Yona varies it by setting. The only shared form in this classification is a teacher citing a named source. Within each report the two formulations distinguish their respective circumstances. The variables refer to different questions, hearing from a father and hearing at home. -/
namespace Talmud.PedatAndTheTwoFormsOfAttribution
open Catalog

def words : List String := ["וְדִכְוָותָהּ.", "אָמֵן", "אָמֵן.", "שְׂמַע", "שְׁמַע.", "תּוּרְגְּמָן", "שֶׁהוּא", "עוֹמֵד", "לִפְנֵי", "חָכָם", "אֵינוֹ", "רַשַּׁאי", "לֹא", "לְשַׁנּוֹת", "וְלֹא", "לְכַנּוֹת", "וְלֹא", "לְהוֹסִיף", "אֶלָּא", "אִם", "כֵּן", "הָיָה", "אָבִיו", "אוֹ", "רַבּוֹ.", "רִבִּי", "פְדָת", "הֲוָה", "אֲמוֹרָא", "דְרִבִּי", "יָסָא.", "מִילִּין", "דִּשְׁמַע", "מִן", "אָבוֹי", "הֲוָה", "אֲמַר.", "כָּךְ", "אָמַר", "רִבִּי", "בְשֵׁם", "אַבָּא.", "מִילִּין", "דְּלָא", "שְׁמַע", "מִן", "אָבוֹי", "הֲוָה", "אֲמַר.", "כֵּן", "אָמַר", "רִבִּי", "בְשֵׁם", "רִבִּי", "לָעְזָר.", "בַּר", "יָשִׁיטָא", "הֲוָה", "אֲמוֹרָא", "דְרִבִּי", "אָחָא.", "מִילִּין", "דִּשְׁמַע", "מִן", "אָבוֹי", "הֲוָה", "אֲמַר.", "כֵּן", "אָמַר", "רִבִּי", "בְשֵׁם", "אַבָּא.", "מִילִּין", "דְּלָא", "שְׁמַע", "מִן", "אָבוֹי", "הֲוָה", "אֲמַר.", "כֵּן", "אָמַר", "רִבִּי", "בְשֵׁם", "רִבִּי", "חִינְנָה.", "רִבִּי", "מָנָא", "כַד", "דַּהֶוָה", "מוֹרֵי", "בַחֲבוּרָתָה.", "מִילִּין", "דִּשְׁמַע", "מִן", "אָבוֹי", "בְבֵיתָא", "הֲוָה", "אֲמַר.", "כֵּן", "אָמַר", "רִבִּי", "בְשֵׁם", "רִבִּי", "יוֹנָה.", "מִילִּין", "דִּשְׁמַע", "מִן", "אָבוֹי", "בְבֵית", "וַועֲדָא", "הֲוָה", "אֲמַר.", "כֵּן", "אָמַר", "רִבִּי", "יוֹנָה."]

inductive Citation where
 | father | named | direct
 deriving DecidableEq
def pedat (heard : Bool) := if heard then Citation.father else Citation.named
def venue (home : Bool) := if home then Citation.named else Citation.direct

def inPassage (p : Person) : Bool :=
  if p = «rabbi-pedat» then decide ((words.drop 25).take 2 = ["רִבִּי", "פְדָת"]) else
  if p = «rabbi-yonah» then decide ((words.drop 102).take 2 = ["רִבִּי", "יוֹנָה."]) else
  false

theorem textualCase (heard home : Bool) :
    (inPassage «rabbi-pedat» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 25).take 6 = ["רִבִּי", "פְדָת", "הֲוָה", "אֲמוֹרָא", "דְרִבִּי", "יָסָא."] ∧
     (words.drop 31).take 4 = ["מִילִּין", "דִּשְׁמַע", "מִן", "אָבוֹי"] ∧
     (words.drop 37).take 5 = ["כָּךְ", "אָמַר", "רִבִּי", "בְשֵׁם", "אַבָּא."] ∧
     (words.drop 49).take 6 = ["כֵּן", "אָמַר", "רִבִּי", "בְשֵׁם", "רִבִּי", "לָעְזָר."]) ∧
    (pedat heard = venue home ↔ heard = false ∧ home = true) := by
  refine ⟨by decide, ?_⟩
  cases heard <;> cases home <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-pedat» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 91).take 5 = ["מִילִּין", "דִּשְׁמַע", "מִן", "אָבוֹי", "בְבֵיתָא"] ∧
     (words.drop 104).take 6 = ["מִילִּין", "דִּשְׁמַע", "מִן", "אָבוֹי", "בְבֵית", "וַועֲדָא"] ∧
     (words.drop 112).take 4 = ["כֵּן", "אָמַר", "רִבִּי", "יוֹנָה."]) ∧
    ((pedat a = pedat b ↔ a = b) ∧ (venue a = venue b ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PedatAndTheTwoFormsOfAttribution
