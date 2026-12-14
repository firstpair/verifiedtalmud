import VerifiedTalmud.Catalog
/-! 3:7:5. The numbers are sample positions in the portion: after ten verses read on Shabbat and three in the week, it begins after thirteen. The weekday readings do not count, as in the Mishna; the reading resumes where Shabbat left off. Rabbi Zeira, Abba bar Yirmeya and Rav Mattana transmit it. -/
namespace Talmud.WeekdayReadingNotCounted
open Catalog

def words : List String := ["וְאֵין", "עוֹלֶה", "לָהֶם", "מִן", "הַחֶשְׁבּוֹן.", "אִית", "תַּנָּיִי", "תַנֵּי.", "עוֹלֶה", "לָהֶם", "מִן", "הַחֶשְׁבּוֹן.", "רִבִּי", "זְעוּרָה", "אַבָּא", "בַּר", "יִרְמְיָה", "רַב", "מַתָּנָה", "בְשֵׁם", "שְׁמוּאֵל.", "הֲלָכָה", "כְמִי", "שֶׁהוּא", "אוֹמֵר.", "אֵינוֹ", "עוֹלֶה", "לָהֶם", "מִן", "הַחֶשְׁבּוֹן.", "כְּמַתְנִיתִן."]

abbrev nextStart (shabbatEnd weekdayRead : Nat) (counts : Bool) : Nat := if counts then shabbatEnd + weekdayRead else shabbatEnd

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 12).take 3 = ["רִבִּי", "זְעוּרָה", "אַבָּא"]) else
  if p = «rebbi-abba-b-jeremiah» then decide ((words.drop 14).take 4 = ["אַבָּא", "בַּר", "יִרְמְיָה", "רַב"]) else
  if p = «rav-matenah» then decide ((words.drop 17).take 3 = ["רַב", "מַתָּנָה", "בְשֵׁם"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 19).take 2 = ["בְשֵׁם", "שְׁמוּאֵל."]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rebbi-abba-b-jeremiah» = true ∧
     inPassage «rav-matenah» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 7 = ["אִית", "תַּנָּיִי", "תַנֵּי.", "עוֹלֶה", "לָהֶם", "מִן", "הַחֶשְׁבּוֹן."]) ∧
    (nextStart 10 3 true = 13) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «rebbi-abba-b-jeremiah» = true ∧
     inPassage «rav-matenah» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 21).take 9 = ["הֲלָכָה", "כְמִי", "שֶׁהוּא", "אוֹמֵר.", "אֵינוֹ", "עוֹלֶה", "לָהֶם", "מִן", "הַחֶשְׁבּוֹן."]) ∧
    (nextStart 10 3 false = 10 ∧ nextStart 10 3 false < nextStart 10 3 true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WeekdayReadingNotCounted
