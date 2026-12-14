import VerifiedTalmud.Catalog
/-! 123a:11–13. The flag records Reuben’s sin; with it the birthright passes to Joseph. Rabbi Ḥelbo asks Rabbi Shmuel bar Naḥmani why Joseph in particular. The birthright was fit to come from Rachel; Leah’s prayer took it first, and Rachel’s modesty brought it back to her son. Rabbi Yonatan, Rabbi Shmuel bar Naḥmani’s teacher, is taken as Rabbi Yonatan ben Elazar. -/
namespace Talmud.BirthrightFromReubenToJoseph
open Catalog

def paragraph11 : List String := ["בעא", "מיניה", "ר'", "חלבו", "מרבי", "שמואל", "בר", "נחמני", "מה", "ראה", "יעקב", "שנטל", "בכורה", "מראובן", "ונתנה", "ליוסף", "מה", "ראה", "ובחללו", "יצועי", "אביו", "כתיב", "אלא", "מה", "ראה", "שנתנה", "ליוסף"]
def paragraph12 : List String := ["אמשול", "לך", "משל", "למה", "הדבר", "דומה", "לבעל", "הבית", "שגדל", "יתום", "בתוך", "ביתו", "לימים", "העשיר", "אותו", "יתום", "ואמר", "אהניהו", "לבעל", "הבית", "מנכסי", "א\"ל", "ואי", "לאו", "דחטא", "ראובן", "לא", "מהני", "ליה", "ליוסף", "ולא", "מדעם"]
def paragraph13 : List String := ["אלא", "ר'", "יונתן", "רבך", "לא", "כך", "אמר", "ראויה", "היתה", "בכורה", "לצאת", "מרחל", "דכתיב", "(בראשית", "לז,", "ב)", "אלה", "תולדות", "יעקב", "יוסף", "אלא", "שקדמתה", "לאה", "ברחמים", "ומתוך", "צניעות", "שהיתה", "בה", "ברחל", "החזירה", "הקב\"ה", "לה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
def firstbornSon (reubenSinned : Bool) : Person := if reubenSinned then «joseph» else «reuben»
def firstbornMother (leahPrayedFirst : Bool) : Person := if leahPrayedFirst then «leah» else «rachel»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-helbo» then decide ((words.drop 3).take 3 = ["חלבו", "מרבי", "שמואל"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 5).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «jacob» then decide ((words.drop 10).take 2 = ["יעקב", "שנטל"]) else
  if p = «reuben» then decide ((words.drop 13).take 2 = ["מראובן", "ונתנה"]) else
  if p = «joseph» then decide ((words.drop 15).take 2 = ["ליוסף", "מה"]) else
  if p = «rabbi-yonatan-b-elazar» then decide ((words.drop 61).take 2 = ["יונתן", "רבך"]) else
  if p = «rachel» then decide ((words.drop 70).take 2 = ["מרחל", "דכתיב"]) else
  if p = «leah» then decide ((words.drop 81).take 2 = ["לאה", "ברחמים"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-helbo» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «jacob» = true ∧
     inPassage «reuben» = true ∧
     inPassage «joseph» = true ∧
     inPassage «rabbi-yonatan-b-elazar» = true ∧
     inPassage «rachel» = true ∧
     inPassage «leah» = true ∧
     (words.drop 8).take 8 = ["מה", "ראה", "יעקב", "שנטל", "בכורה", "מראובן", "ונתנה", "ליוסף"]) ∧
    (firstbornSon true = «joseph» ∧ firstbornSon false = «reuben») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-helbo» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «jacob» = true ∧
     inPassage «reuben» = true ∧
     inPassage «joseph» = true ∧
     inPassage «rabbi-yonatan-b-elazar» = true ∧
     inPassage «rachel» = true ∧
     inPassage «leah» = true ∧
     (words.drop 66).take 5 = ["ראויה", "היתה", "בכורה", "לצאת", "מרחל"]) ∧
    (firstbornMother true = «leah» ∧ firstbornMother false = «rachel») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BirthrightFromReubenToJoseph
