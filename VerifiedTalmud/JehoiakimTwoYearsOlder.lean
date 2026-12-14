import VerifiedTalmud.Catalog
/-! 5b:11–12. Because of the contest with Jehoiakim, who was two years older. The ages at accession are taken from 2 Kings 23:31 and 23:36 (23 and 25), three months apart. Jehoiakim was older, but Jehoahaz was first to reign. Rabbi Yoḥanan identifies Yoḥanan, the firstborn of Josiah, with Jehoahaz. -/
namespace Talmud.JehoiakimTwoYearsOlder
open Catalog

def paragraph11 : List String := ["ואת", "יהואחז", "מפני", "יהויקים", "שהיה", "גדול", "ממנו", "שתי", "שנים", "ומי", "קשיש", "והכתיב", "(דברי", "הימים", "א", "ג,", "טו)", "ובני", "יאשיה", "הבכור", "יוחנן", "והשני", "יהויקים", "והשלישי", "צדקיהו", "והרביעי", "שלום", "וא\"ר", "יוחנן", "הוא", "יהואחז", "הוא", "צדקיהו", "הוא", "שלום"]
def paragraph12 : List String := ["אלא", "לעולם", "יהויקים", "קשיש", "ואמאי", "קרי", "ליה", "בכור", "שהוא", "בכור", "למלכות", "ומי", "מוקמינן", "זוטא", "קמי", "קשישא", "והכתיב", "(דברי", "הימים", "ב", "כא,", "ג)", "ואת", "הממלכה", "נתן", "ליהורם", "כי", "הוא", "הבכור", "ההוא", "ממלא", "מקום", "אבותיו", "הוה"]

def words : List String := paragraph11 ++ paragraph12
abbrev ageGap (jehoiakim jehoahaz : Nat) : Nat := jehoiakim - jehoahaz
def reignOrder : List Person := [«jehoahaz-of-judah», «jehoiakim»]

def inPassage (p : Person) : Bool :=
  if p = «jehoahaz-of-judah» then decide ((words.drop 0).take 3 = ["ואת", "יהואחז", "מפני"]) else
  if p = «jehoiakim» then decide ((words.drop 2).take 3 = ["מפני", "יהויקים", "שהיה"]) else
  if p = «josiah» then decide ((words.drop 17).take 3 = ["ובני", "יאשיה", "הבכור"]) else
  if p = «zedekiah» then decide ((words.drop 23).take 2 = ["והשלישי", "צדקיהו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 27).take 3 = ["וא\"ר", "יוחנן", "הוא"]) else
  false

theorem textualCase  :
    (inPassage «jehoahaz-of-judah» = true ∧
     inPassage «jehoiakim» = true ∧
     inPassage «josiah» = true ∧
     inPassage «zedekiah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 5 = ["שהיה", "גדול", "ממנו", "שתי", "שנים"]) ∧
    (ageGap 25 23 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «jehoahaz-of-judah» = true ∧
     inPassage «jehoiakim» = true ∧
     inPassage «josiah» = true ∧
     inPassage «zedekiah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 43).take 3 = ["שהוא", "בכור", "למלכות"]) ∧
    (reignOrder.head? = some «jehoahaz-of-judah» ∧ reignOrder.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JehoiakimTwoYearsOlder
